(* Structural interface only. All analysis decisions are made by the extracted
   Gallina implementation; mathematical integers are represented by Zarith. *)
module Core = Watercheck_verified_core.Verified_core

let operator = function
  | Syntax.Exp.Eq -> Core.Eq0
  | Lt -> Core.Lt0
  | Gt -> Core.Gt0
  | Ne -> Core.Ne
  | Le -> Core.Le
  | Ge -> Core.Ge
  | Plus -> Core.Add
  | Minus -> Core.Sub
  | Times -> Core.Mul

let rec expression = function
  | Syntax.Exp.Int n -> Core.Lit (Z.of_int n)
  | Var x -> Core.Var x
  | Loc x -> Core.Addr x
  | At x -> Core.Deref x
  | Read_int -> Core.Input
  | Uop (Uplus, e) -> Core.Pos (expression e)
  | Uop (Uminus, e) -> Core.Neg (expression e)
  | Bop (op, a, b) -> Core.Binary (operator op, expression a, expression b)

let rec program Syntax.Cmd.{ lbl; cmd } =
  let l = Z.of_int lbl in
  match cmd with
  | Assign (x, e) -> Core.Assign (l, x, expression e)
  | Update_at (x, e) -> Core.Store (l, x, expression e)
  | Seq (a, b) -> Core.Sequence (l, program a, program b)
  | Cond (e, a, b) -> Core.Conditional (l, expression e, program a, program b)
  | Repeat (body, ghost, e) ->
      Core.Repeat (l, program body, Z.of_int ghost, expression e)
  | Goto e -> Core.Goto (l, expression e)

let rec natural n = if n = 0 then Core.O else Core.S (natural (n - 1))

let residue_policy ~residue_limit ~residue_delay =
  if residue_limit < 0 || residue_delay < 0 then
    invalid_arg "residue limit and residue delay must be nonnegative";
  (* Larger ceilings are equivalent for canonical sets over these moduli. *)
  let maximum = Z.to_int (Z.max Core.modulus_left Core.modulus_right) in
  let residue_ceiling = natural (min residue_limit maximum) in
  let residue_delay = Z.of_int residue_delay in
  Core.{residue_ceiling;residue_delay;track_cycles=true}

let analyze ?(widen_delay = 3) ?(residue_limit = 32) ?(residue_delay = 2) ?(narrow = true) p =
  if widen_delay < 0 then invalid_arg "widening delay must be nonnegative";
  Core.analyze (Z.of_int Sys.int_size) (Z.of_int widen_delay)
    (residue_policy ~residue_limit ~residue_delay) narrow (program p)

let point = function
  | Core.Normal n -> "L" ^ Z.to_string n
  | Ghost n -> "G" ^ Z.to_string n
  | End -> "END"

let candidate = function
  | Core.P1At (p, x) -> Printf.sprintf "P1 (%s, %s)" (point p) x
  | P2At (p, x, y) -> Printf.sprintf "P2 (%s, %s, %s)" (point p) x y

let reason () = "invalid-program"

let format = function
  | Core.Unknown -> "UNKNOWN: " ^ reason ()
  | Checked (_, [], _, _) -> "ABSENT: P1 and P2 excluded from every reachable state"
  | Checked (_, marks, _, _) ->
      "MAYBE: watermark candidates\n" ^ String.concat "\n" (List.map candidate marks)

let statistics = function
  | Core.Unknown -> ""
  | Checked (_, marks, changes, widened) ->
      Printf.sprintf "updates=%s widenings=%s candidates=%d"
        (Z.to_string changes) (Z.to_string widened) (List.length marks)

let watermarks = function
  | Core.Unknown -> Error ()
  | Checked (_, marks, _, _) -> Ok marks
