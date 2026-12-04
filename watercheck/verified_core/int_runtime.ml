module Exact = Binary_int

(* Large values are strictly outside the signed machine range. Every
   result that fits is normalized to Small. *)
type t = Small of int | Large of Exact.z

let zero = Small 0
let one = Small 1
let of_int n = Small n

let rec positive_of_bits n =
  if n = 1 then Exact.XH
  else
    let high = positive_of_bits (n lsr 1) in
    if n land 1 = 0 then Exact.XO high else Exact.XI high

let exact_of_int n =
  if n = 0 then Exact.Z0
  else if n < 0 then Exact.Zneg (positive_of_bits (-n))
  else Exact.Zpos (positive_of_bits n)

let to_exact = function Small n -> exact_of_int n | Large z -> z
let exact_min = exact_of_int Int.min_int
let exact_max = exact_of_int Int.max_int

let rec bits_of_positive = function
  | Exact.XH -> 1
  | Exact.XO p -> bits_of_positive p lsl 1
  | Exact.XI p -> (bits_of_positive p lsl 1) lor 1

let of_exact = function
  | Exact.Z0 -> zero
  | Exact.Zpos p as z ->
      if Exact.Z.compare z exact_max = Exact.Gt then Large z
      else Small (bits_of_positive p)
  | Exact.Zneg p as z ->
      if Exact.Z.compare z exact_min = Exact.Lt then Large z
      else Small (-(bits_of_positive p))

let to_int = function
  | Small x -> x
  | Large _ -> invalid_arg "integer outside the OCaml int range"

let add a b =
  match a, b with
  | Small 0, v | v, Small 0 -> v
  | Small x, Small y ->
      (match Exact.checked_add x y with
       | Some r -> Small r
       | None -> of_exact (Exact.Z.add (exact_of_int x) (exact_of_int y)))
  | _ -> of_exact (Exact.Z.add (to_exact a) (to_exact b))

let sub a b =
  match a, b with
  | v, Small 0 -> v
  | Small x, Small y ->
      (match Exact.checked_sub x y with
       | Some r -> Small r
       | None -> of_exact (Exact.Z.sub (exact_of_int x) (exact_of_int y)))
  | _ -> of_exact (Exact.Z.sub (to_exact a) (to_exact b))

let mul a b =
  match a, b with
  | Small 0, _ | _, Small 0 -> zero
  | Small 1, v | v, Small 1 -> v
  | Small x, Small y ->
      (match Exact.checked_mul x y with
       | Some r -> Small r
       | None -> of_exact (Exact.Z.mul (exact_of_int x) (exact_of_int y)))
  | _ -> of_exact (Exact.Z.mul (to_exact a) (to_exact b))

let neg = function
  | Small x when x <> Int.min_int -> Small (-x)
  | x -> of_exact (Exact.Z.opp (to_exact x))

let abs = function Small x when x >= 0 -> Small x | Large (Exact.Zpos _) as x -> x | x -> neg x
let succ x = add x one
let pred x = sub x one
let twice x = add x x
let twice_plus_one x = succ (twice x)

let compare a b =
  match a, b with
  | Small x, Small y -> Int.compare x y
  | Small _, Large (Exact.Zpos _) | Large (Exact.Zneg _), Small _ -> -1
  | Small _, Large (Exact.Zneg _) | Large (Exact.Zpos _), Small _ -> 1
  | _ -> (match Exact.Z.compare (to_exact a) (to_exact b) with
          | Exact.Lt -> -1 | Exact.Eq -> 0 | Exact.Gt -> 1)

let equal a b = compare a b = 0
let lt a b = compare a b < 0
let le a b = compare a b <= 0
let min a b = if le a b then a else b
let max a b = if le a b then b else a

(* Rocq's quotient rounds down and its remainder has the divisor's sign.
   OCaml division rounds toward zero. *)
let adjust_quotient r y = r <> 0 && (r lxor y) < 0

let div_eucl a b =
  match a, b with
  | _, Small 0 -> zero, a
  | Small x, Small y when x <> Int.min_int || y <> -1 ->
      let q = x / y and r = x mod y in
      if adjust_quotient r y then Small (q - 1), Small (r + y)
      else Small q, Small r
  | _ ->
      let q, r = Exact.Z.div_eucl (to_exact a) (to_exact b) in
      of_exact q, of_exact r

let div a b = fst (div_eucl a b)

let modulo a b =
  match a, b with
  | _, Small 0 -> a
  | Small _, Small (-1) -> zero
  | Small x, Small y ->
      let r = x mod y in
      Small (if adjust_quotient r y then r + y else r)
  | _ -> snd (div_eucl a b)

let rec gcd_nonnegative x y =
  if y = 0 then x else gcd_nonnegative y (x mod y)

let gcd a b =
  match a, b with
  | Small x, Small y when x <> Int.min_int && y <> Int.min_int ->
      Small (gcd_nonnegative (Int.abs x) (Int.abs y))
  | _ -> of_exact (Exact.Z.gcd (to_exact a) (to_exact b))

let to_string = function
  | Small x -> string_of_int x
  | Large z ->
      let negative = match z with Exact.Zneg _ -> true | _ -> false in
      let ten = exact_of_int 10 in
      let rec digits z acc =
        match z with
        | Exact.Z0 -> acc
        | _ ->
            let q, r = Exact.Z.div_eucl z ten in
            let digit = Char.chr (Char.code '0' + to_int (of_exact r)) in
            digits q (digit :: acc)
      in
      let chars = digits (if negative then Exact.Z.opp z else z) [] in
      String.of_seq (List.to_seq (if negative then '-' :: chars else chars))

let of_string s =
  match int_of_string_opt s with
  | Some x -> Small x
  | None ->
      let length = String.length s in
      let negative = length > 0 && s.[0] = '-' in
      let start = if negative || (length > 0 && s.[0] = '+') then 1 else 0 in
      if start = length then invalid_arg "invalid integer";
      let ten = Small 10 in
      let value = ref zero in
      for i = start to length - 1 do
        let digit = Char.code s.[i] - Char.code '0' in
        if digit < 0 || digit > 9 then invalid_arg "invalid integer";
        value := add (mul !value ten) (Small digit)
      done;
      if negative then neg !value else !value

let case_positive odd even unit = function
  | Small 1 | Large (Exact.Zpos Exact.XH) -> unit ()
  | Small p -> (if p land 1 = 0 then even else odd) (Small (p lsr 1))
  | Large (Exact.Zpos (Exact.XO p)) -> even (of_exact (Exact.Zpos p))
  | Large (Exact.Zpos (Exact.XI p)) -> odd (of_exact (Exact.Zpos p))
  | Large _ -> invalid_arg "expected a positive integer"

let case_natural zero_case positive = function
  | Small 0 -> zero_case ()
  | n -> positive n

let case_signed zero_case positive negative = function
  | Small 0 -> zero_case ()
  | Small x as n -> if x < 0 then negative (neg n) else positive n
  | Large (Exact.Zneg p) -> negative (Large (Exact.Zpos p))
  | Large _ as z -> positive z
