(* The primitives used by Binary_int have the same signed, wrapping
   semantics as OCaml int on a 64-bit runtime. *)
type t = int

let of_int x = x
let add = Int.add
let sub = Int.sub
let mul = Int.mul
let les (x : t) y = x <= y
