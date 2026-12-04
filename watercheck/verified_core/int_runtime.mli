type t

val zero : t
val one : t
val of_int : int -> t
val to_int : t -> int
val of_string : string -> t
val to_string : t -> string

val add : t -> t -> t
val sub : t -> t -> t
val mul : t -> t -> t
val neg : t -> t
val abs : t -> t
val succ : t -> t
val pred : t -> t
val twice : t -> t
val twice_plus_one : t -> t
val compare : t -> t -> int
val equal : t -> t -> bool
val lt : t -> t -> bool
val le : t -> t -> bool
val min : t -> t -> t
val max : t -> t -> t
val div_eucl : t -> t -> t * t
val div : t -> t -> t
val modulo : t -> t -> t
val gcd : t -> t -> t

val case_positive : (t -> 'a) -> (t -> 'a) -> (unit -> 'a) -> t -> 'a
val case_natural : (unit -> 'a) -> (t -> 'a) -> t -> 'a
val case_signed : (unit -> 'a) -> (t -> 'a) -> (t -> 'a) -> t -> 'a
