From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNativeString ExtrOCamlInt63.
From DAnalyzer.Project3.Executable Require Import Soundness MachineInt.
From DAnalyzer.Project3.Skeleton Require Import Interpreter.

Set Extraction Output Directory "watercheck/verified_core".

(* Keep the exact binary representation in the fallback. The checked word
   operations extract separately from the unbounded integer mappings below. *)
Extraction "binary_int.ml" checked_add checked_sub checked_mul
  Z.add Z.sub Z.mul Z.opp Z.compare Z.div_eucl Z.gcd.

Extraction Blacklist Int_runtime Binary_int Uint63.
Extract Inductive positive => "Int_runtime.t"
  [ "Int_runtime.twice_plus_one" "Int_runtime.twice" "Int_runtime.one" ]
  "Int_runtime.case_positive".
Extract Inductive N => "Int_runtime.t" [ "Int_runtime.zero" "(fun p -> p)" ]
  "Int_runtime.case_natural".
Extract Inductive Z => "Int_runtime.t"
  [ "Int_runtime.zero" "(fun p -> p)" "Int_runtime.neg" ] "Int_runtime.case_signed".

(* This backend implements the mathematical operations exactly. Subtraction
   on N and positive saturates at zero and one, respectively. *)
Extract Constant Pos.add => "Int_runtime.add".
Extract Constant Pos.succ => "Int_runtime.succ".
Extract Constant Pos.pred => "(fun x -> Int_runtime.max Int_runtime.one (Int_runtime.pred x))".
Extract Constant Pos.sub => "(fun x y -> Int_runtime.max Int_runtime.one (Int_runtime.sub x y))".
Extract Constant Pos.mul => "Int_runtime.mul".
Extract Constant Pos.min => "Int_runtime.min".
Extract Constant Pos.max => "Int_runtime.max".
Extract Constant Pos.eqb => "Int_runtime.equal".
Extract Constant Pos.eq_dec => "Int_runtime.equal".
Extract Constant Pos.compare =>
  "(fun x y -> let c = Int_runtime.compare x y in if c < 0 then Lt else if c > 0 then Gt else Eq)".
Extract Constant Pos.compare_cont =>
  "(fun eq x y -> let c = Int_runtime.compare x y in if c < 0 then Lt else if c > 0 then Gt else eq)".

Extract Constant N.add => "Int_runtime.add".
Extract Constant N.succ => "Int_runtime.succ".
Extract Constant N.pred => "(fun x -> Int_runtime.max Int_runtime.zero (Int_runtime.pred x))".
Extract Constant N.sub => "(fun x y -> Int_runtime.max Int_runtime.zero (Int_runtime.sub x y))".
Extract Constant N.mul => "Int_runtime.mul".
Extract Constant N.min => "Int_runtime.min".
Extract Constant N.max => "Int_runtime.max".
Extract Constant N.eqb => "Int_runtime.equal".
Extract Constant N.leb => "Int_runtime.le".
Extract Constant N.ltb => "Int_runtime.lt".
Extract Constant N.compare =>
  "(fun x y -> let c = Int_runtime.compare x y in if c < 0 then Lt else if c > 0 then Gt else Eq)".

Extract Constant Z.add => "Int_runtime.add".
Extract Constant Z.sub => "Int_runtime.sub".
Extract Constant Z.mul => "Int_runtime.mul".
Extract Constant Z.succ => "Int_runtime.succ".
Extract Constant Z.pred => "Int_runtime.pred".
Extract Constant Z.opp => "Int_runtime.neg".
Extract Constant Z.abs => "Int_runtime.abs".
Extract Constant Z.min => "Int_runtime.min".
Extract Constant Z.max => "Int_runtime.max".
Extract Constant Z.eqb => "Int_runtime.equal".
Extract Constant Z.eq_dec => "Int_runtime.equal".
Extract Constant Z.leb => "Int_runtime.le".
Extract Constant Z.ltb => "Int_runtime.lt".
Extract Constant Z.compare =>
  "(fun x y -> let c = Int_runtime.compare x y in if c < 0 then Lt else if c > 0 then Gt else Eq)".
Extract Constant Z.to_N => "(fun x -> Int_runtime.max Int_runtime.zero x)".
Extract Constant Z.of_N => "(fun x -> x)".
Extract Constant Z.abs_N => "Int_runtime.abs".
Extract Constant Z.div_eucl => "Int_runtime.div_eucl".
Extract Constant Z.div => "Int_runtime.div".
Extract Constant Z.modulo => "Int_runtime.modulo".
Extract Constant Z.gcd => "Int_runtime.gcd".

Extraction "verified_core.ml" analyze analyze_with analyze4_with default_residue_policy check_invariant candidates
  Narrowing.narrowing_step included
  compile variables initial lookup_state point_key key_point
  Memory.leb abstract_filter evaluate assign normalize
  execute concrete_eval concrete_step.
