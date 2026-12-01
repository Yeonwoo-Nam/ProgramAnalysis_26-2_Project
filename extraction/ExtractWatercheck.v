From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNativeString ExtrOcamlZBigInt.
From DAnalyzer.Project3.Executable Require Import Soundness.
From DAnalyzer.Project3.Skeleton Require Import Interpreter.

(* Z and N use Zarith; source machine arithmetic is modeled explicitly in
   Gallina. In particular, do not import ExtrOcamlZInt. *)
Set Extraction Output Directory "watercheck/verified_core".
Extraction "verified_core.ml" analyze default_residue_policy check_invariant candidates
  Narrowing.narrowing_step included
  compile variables initial lookup_state point_key key_point
  Memory.leb abstract_filter evaluate assign normalize
  execute concrete_eval concrete_step.
