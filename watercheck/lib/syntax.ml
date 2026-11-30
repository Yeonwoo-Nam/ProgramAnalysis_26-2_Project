(*
 * SNU 4190.664A Static Program Analysis
 *)

module Exp = struct
  type id = string
  type uop = Uplus | Uminus
  type bop = Eq | Lt | Gt | Ne | Le | Ge | Plus | Minus | Times

  type t =
    | Var of id
    | Int of int
    | Bop of bop * t * t
    | Uop of uop * t
    | Loc of id
    | At of id
    | Read_int

  let string_of_uop : uop -> string = function Uplus -> "+" | Uminus -> "-"

  let string_of_bop : bop -> string = function
    | Eq -> "="
    | Lt -> "<"
    | Gt -> ">"
    | Ne -> "<>"
    | Le -> "<="
    | Ge -> ">="
    | Plus -> "+"
    | Minus -> "-"
    | Times -> "*"

  let rec string_of_t : t -> string = function
    | Var id -> id
    | Int n -> string_of_int n
    | Bop (op, e1, e2) ->
        Printf.sprintf "(%s %s %s)" (string_of_t e1) (string_of_bop op)
          (string_of_t e2)
    | Uop (op, e) -> Printf.sprintf "(%s %s)" (string_of_uop op) (string_of_t e)
    | Loc id -> Printf.sprintf "&%s" id
    | At id -> Printf.sprintf "*%s" id
    | Read_int -> "readInt"
end

module Cmd = struct
  (** Program points.
      - [Normal n]: just before command [n].
      - [Ghost g]: the condition test of the [repeat] whose ghost label is [g],
        reached after its body.
      - [End]: the program has terminated (also reached by a goto to a label
        that does not exist). *)
  type lbl = Normal of int | Ghost of int | End

  let compare_lbl (l1 : lbl) (l2 : lbl) : int =
    match (l1, l2) with
    | Normal a, Normal b | Ghost a, Ghost b -> Int.compare a b
    | Normal _, _ -> -1
    | _, Normal _ -> 1
    | Ghost _, End -> -1
    | End, Ghost _ -> 1
    | End, End -> 0

  type lbl_t = { lbl : int; cmd : t }

  and t =
    | Assign of string * Exp.t
    | Update_at of string * Exp.t
    | Seq of lbl_t * lbl_t
    | Cond of Exp.t * lbl_t * lbl_t
    | Repeat of lbl_t * int (* ghost *) * Exp.t
    | Goto of Exp.t

  module Lbl_map = struct
    include Map.Make (struct
      type t = lbl

      let compare = compare_lbl
    end)

    let string_of_key : key -> string = function
      | Normal lbl -> Printf.sprintf "[L]%3d" lbl (* normal [L]abel *)
      | Ghost glbl -> Printf.sprintf "[G]%3d" glbl (* [G]host label *)
      | End -> "[END]"
  end

  let tabulate (l_cmd : lbl_t) : t Lbl_map.t =
    let rec tabulate' { lbl; cmd } tbl =
      let tbl = Lbl_map.add (Normal lbl) cmd tbl in
      match cmd with
      | Seq (c1, c2) -> tbl |> tabulate' c1 |> tabulate' c2
      | Cond (_, c1, c2) -> tbl |> tabulate' c1 |> tabulate' c2
      | Repeat (c, glbl, _) ->
          tbl |> Lbl_map.add (Ghost glbl) cmd |> tabulate' c
      | _ -> tbl
    in
    tabulate' l_cmd Lbl_map.empty

  let relabel (lc : lbl_t) : lbl_t =
    let rec relabel' lbl { cmd; _ } =
      let lbl = lbl + 1 in
      let cmd, lbl' =
        match cmd with
        | Seq (c1, c2) ->
            let c1, lbl = relabel' lbl c1 in
            let c2, lbl = relabel' lbl c2 in
            (Seq (c1, c2), lbl)
        | Cond (pred, con, alt) ->
            let con, lbl = relabel' lbl con in
            let alt, lbl = relabel' lbl alt in
            (Cond (pred, con, alt), lbl)
        | Repeat (c, _, e) ->
            let c, lbl = relabel' lbl c in
            let lbl = lbl + 1 in
            (Repeat (c, lbl, e), lbl)
        | cmd -> (cmd, lbl)
      in
      ({ lbl; cmd }, lbl')
    in
    fst @@ relabel' 0 lc

  let indent (lvl : int) (f : 'a -> string) : 'a -> string =
   fun x -> String.init (2 * lvl) (fun _ -> ' ') ^ f x

  let string_of_lbl : lbl -> string = function
    | Normal l | Ghost l -> string_of_int l
    | End -> "end"

  let rec string_of_t ?(lvl : int = 0) : t -> string =
    indent lvl @@ function
    | Assign (id, e) -> Printf.sprintf "%s ≔ %s" id (Exp.string_of_t e)
    | Update_at (id, e) -> Printf.sprintf "*%s ≔ %s" id (Exp.string_of_t e)
    | Seq (c1, c2) ->
        (* let lvl = lvl + 1 in *)
        Printf.sprintf "\n%s;\n%s" (string_of_lbl_t ~lvl c1)
          (string_of_lbl_t ~lvl c2)
    | Cond (pred, con, alt) ->
        let lvl = lvl + 1 in
        Printf.sprintf "if %s then\n%s else\n%s" (Exp.string_of_t pred)
          (string_of_lbl_t ~lvl con) (string_of_lbl_t ~lvl alt)
    | Repeat (c, l, e) ->
        Printf.sprintf "repeat\n%s\n%3d: " (string_of_lbl_t ~lvl:(lvl + 1) c) l
        ^ (indent lvl @@ Printf.sprintf "while %s") (Exp.string_of_t e)
    | Goto e -> Printf.sprintf "goto %s" (Exp.string_of_t e)

  and string_of_lbl_t ?(lvl : int = 0) { lbl; cmd } =
    Printf.sprintf "%3d: %s" lbl (string_of_t ~lvl cmd)
end
