(*
 * SNU 4190.664A Static Program Analysis
 *)

open Syntax

module Watermark = struct
  let magic = 260401
  let check = 123
end

module Loc = struct
  type t = Exp.id

  module Map = Map.Make (struct
    type nonrec t = t

    let compare = String.compare
  end)
end

module Value = struct
  type t = Int of int | Loc of Loc.t

  let compare v1 v2 =
    match (v1, v2) with
    | Int n1, Int n2 -> Int.compare n1 n2
    | Loc a1, Loc a2 -> String.compare a1 a2
    | Int _, Loc _ -> -1 (* arbitrary choice *)
    | Loc _, Int _ -> 1 (* arbitrary choice *)

  let string_of_t = function Int n -> string_of_int n | Loc a -> a
end

module Mem = struct
  type t = Value.t Loc.Map.t

  let empty : t = Loc.Map.empty

  let string_of_t mem =
    let f k v (acc, first) =
      let semicolon = if first then "" else "; " in
      (acc ^ semicolon ^ k ^ " ↦ " ^ Value.string_of_t v, false)
    in
    fst (Loc.Map.fold f mem ("[", true)) ^ "]"

  module Set = struct
    include Set.Make (struct
      type nonrec t = t

      let compare = Loc.Map.compare Value.compare
    end)

    let string_of_t ms =
      let f v (acc, first) =
        let comma = if first then "\n " else ",\n " in
        (acc ^ comma ^ string_of_t v, false)
      in
      let ret, first = fold f ms ("{", true) in
      if first then ret ^ "}" else ret ^ "\n}"
  end
end

exception Type_error of string

let rec intp_exp (m : Mem.t) : Exp.t -> Value.t = function
  | Int n -> Value.Int n
  | Var x -> Loc.Map.find x m
  | At x -> (
      match Loc.Map.find x m with
      | Loc l -> Loc.Map.find l m
      | v ->
          raise
            (Type_error
               ("Location expected but got value " ^ Value.string_of_t v)))
  | Loc x -> Loc x
  | Bop (op, e1, e2) -> (
      let v1 = intp_exp m e1 in
      let v2 = intp_exp m e2 in
      match (v1, v2) with
      | Loc l, _ | _, Loc l ->
          raise (Type_error ("Integer expected but got location " ^ l))
      | Int i1, Int i2 -> (
          match op with
          | Eq -> if i1 = i2 then Int 1 else Int 0
          | Lt -> if i1 < i2 then Int 1 else Int 0
          | Gt -> if i1 > i2 then Int 1 else Int 0
          | Ne -> if i1 <> i2 then Int 1 else Int 0
          | Le -> if i1 <= i2 then Int 1 else Int 0
          | Ge -> if i1 >= i2 then Int 1 else Int 0
          | Plus -> Int (i1 + i2)
          | Minus -> Int (i1 - i2)
          | Times -> Int (i1 * i2)))
  | Uop (op, e) -> (
      let v = intp_exp m e in
      match v with
      | Loc l -> raise (Type_error ("Integer expected but got location " ^ l))
      | Int n -> ( match op with Uplus -> Int n | Uminus -> Int (-n)))
  | Read_int ->
      let module C = Verified_bridge.Core in
      let module Z = Verified_bridge.Z in
      let n = read_int () in
      if C.inputb (Z.of_int n) then Int n
      else
        raise (Type_error (Printf.sprintf "readInt expects an integer in [%s, %s]"
          (Z.to_string C.input_lower) (Z.to_string C.input_upper)))

module Cfg = struct
  type t = Cmd.lbl -> Cmd.lbl

  exception End_of_cfg

  let empty : t = fun _ -> raise End_of_cfg

  let bind (cfg : t) (lbl : Cmd.lbl) (next : Cmd.lbl) : t =
   fun l -> if l = lbl then next else cfg l

  let ( @+ ) cfg (l, next) = bind cfg l next

  type static_flow = { next : t; next_true : t; next_false : t }

  (* The edges are kept in label maps, so a lookup is O(log #labels). *)
  let make (lc : Cmd.lbl_t) (exit : Cmd.lbl) : static_flow =
    let add = Cmd.Lbl_map.add in
    (* (next, next_true, next_false) edge maps *)
    let rec make' Cmd.{ cmd = c; lbl = l } exit (n, t, f) =
      match c with
      | Assign _ | Update_at _ -> (add (Cmd.Normal l) exit n, t, f)
      | Seq (c1, c2) ->
          (add (Cmd.Normal l) (Cmd.Normal c1.lbl) n, t, f)
          |> make' c1 (Cmd.Normal c2.lbl)
          |> make' c2 exit
      | Cond (_, c1, c2) ->
          ( n,
            add (Cmd.Normal l) (Cmd.Normal c1.lbl) t,
            add (Cmd.Normal l) (Cmd.Normal c2.lbl) f )
          |> make' c1 exit |> make' c2 exit
      | Repeat (c, l', _) ->
          ( add (Cmd.Normal l) (Cmd.Normal c.lbl) n,
            add (Cmd.Ghost l') (Cmd.Normal c.lbl) t,
            add (Cmd.Ghost l') exit f )
          |> make' c (Cmd.Ghost l')
      | Goto _ -> (n, t, f)
    in
    let e = Cmd.Lbl_map.empty in
    let n, t, f = make' lc exit (e, e, e) in
    let lookup m l =
      match Cmd.Lbl_map.find_opt l m with
      | Some l' -> l'
      | None -> raise End_of_cfg
    in
    { next = lookup n; next_true = lookup t; next_false = lookup f }
end

(** Transitional interpreter *)
let trans_intp (prog : Cmd.lbl_t) : Mem.t =
  let table = Cmd.tabulate prog in
  let Cfg.{ next; next_true; next_false } = Cfg.make prog Cmd.End in
  let rec run mem (lbl : Cmd.lbl) =
    match lbl with
    | Cmd.Normal _ -> (
        match Cmd.Lbl_map.find lbl table with
        | Assign (x, e) ->
            let v = intp_exp mem e in
            let mem = Loc.Map.add x v mem in
            run mem (next lbl)
        | Update_at (x, e) -> (
            match Loc.Map.find x mem with
            | Int i ->
                raise
                  (Type_error
                     ("Location expected but got value " ^ string_of_int i))
            | Loc l ->
                let v = intp_exp mem e in
                let mem = Loc.Map.add l v mem in
                run mem (next lbl))
        | Seq _ | Repeat _ -> run mem (next lbl)
        | Cond (pred, con, alt) -> (
            match intp_exp mem pred with
            | Loc l ->
                raise (Type_error ("Integer expected but got location " ^ l))
            | Int i ->
                if i <> 0 then run mem (next_true lbl)
                else run mem (next_false lbl))
        | Goto e -> (
            match intp_exp mem e with
            | Loc l ->
                raise (Type_error ("Integer expected but got location " ^ l))
            | Int i ->
                let lbl =
                  (* If the label is "normal," then we go there. If it is the
                     ghost label of a repeat, we go to its condition test.
                     Otherwise (out of bounds), the program terminates. *)
                  if Cmd.Lbl_map.mem (Cmd.Normal i) table then Cmd.Normal i
                  else if Cmd.Lbl_map.mem (Cmd.Ghost i) table then Cmd.Ghost i
                  else Cmd.End
                in
                run mem lbl))
    | Cmd.Ghost _ -> (
        match Cmd.Lbl_map.find lbl table with
        | Repeat (c, l, e) -> (
            match intp_exp mem e with
            | Loc l ->
                raise (Type_error ("Integer expected but got location " ^ l))
            | Int i ->
                if i <> 0 then run mem (next_true lbl)
                else run mem (next_false lbl))
        | _ -> assert false)
    | Cmd.End -> mem
  in
  run Mem.empty (Cmd.Normal prog.lbl)

(* The analysis implementation is generated from Rocq. Unknown results remain
   explicit and cannot become a successful empty watermark list. *)
type abs_sem = Verified_bridge.Core.result

let analysis (prog : Cmd.lbl_t) : abs_sem = Verified_bridge.analyze prog

let watermarks (sem : abs_sem) : (Cmd.lbl * Loc.t) list =
  let module Bridge = Verified_bridge in
  match Bridge.watermarks sem with
  | Error () -> failwith (Bridge.reason ())
  | Ok marks ->
      let locations = function
        | Bridge.Core.P1At (point, x) -> [ (Bridge.label point, x) ]
        | P2At (point, x, y) ->
            let label = Bridge.label point in
            [ (label, x); (label, y) ]
      in
      let compare (label1, x) (label2, y) =
        match Cmd.compare_lbl label1 label2 with
        | 0 -> String.compare x y
        | order -> order
      in
      List.concat_map locations marks |> List.sort_uniq compare
