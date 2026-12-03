From Stdlib Require Import Lia Ring Bool.
From DAnalyzer.Project12.Watermark Require Import Domain.
From DAnalyzer.Project12.Examples Require Import Examples ExecutableExamples.
Import ListNotations.
Open Scope Z_scope.

(* The interval table in Section 2, including infinite and empty intervals. *)
Definition positive_range := IRange (Some 2) (Some 3).
Definition negative_range := IRange (Some (-3)) (Some (-2)).
Definition mixed_range := IRange (Some (-2)) (Some 3).
Example interval_sign_table :
  map (fun ij => imul (fst ij) (snd ij))
    [(positive_range,positive_range); (positive_range,negative_range); (positive_range,mixed_range);
     (negative_range,positive_range); (negative_range,negative_range); (negative_range,mixed_range);
     (mixed_range,positive_range); (mixed_range,negative_range); (mixed_range,mixed_range)] =
    [IRange (Some 4) (Some 9); IRange (Some (-9)) (Some (-4)); IRange (Some (-6)) (Some 9);
     IRange (Some (-9)) (Some (-4)); IRange (Some 4) (Some 9); IRange (Some (-9)) (Some 6);
     IRange (Some (-6)) (Some 9); IRange (Some (-9)) (Some 6); IRange (Some (-6)) (Some 9)].
Proof. vm_compute. reflexivity. Qed.
Example interval_zero_times_unbounded : imul (iconst 0) itop = iconst 0.
Proof. vm_compute. reflexivity. Qed.
Example interval_nonpositive_unbounded :
  imul (IRange (Some 0) None) (IRange None (Some 0)) = IRange None (Some 0).
Proof. vm_compute. reflexivity. Qed.
Example interval_negative_unbounded :
  imul (IRange None (Some (-1))) (IRange None (Some (-1))) = IRange (Some 1) None.
Proof. vm_compute. reflexivity. Qed.
Example interval_empty_product : imul (IRange (Some 2) (Some 1)) itop = IEmpty.
Proof. vm_compute. reflexivity. Qed.

Example congruence_normalization :
  cscale (-2) (Cong 3 2) = Cong 6 2 /\
  cneg (Cong 3 2) = Cong 3 1 /\
  cadd (Cong 2 1) (Cong 2 1) = Cong 2 0 /\
  cjoin (cconst 122) (cconst 124) = Cong 2 0.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example residues_zero_product : rmul RAll (rconst 0) = rconst 0.
Proof. vm_compute. reflexivity. Qed.
Example residues_empty_operations :
  rmul (RSet []) RAll = RSet [] /\ radd RAll (RSet []) = RSet [].
Proof. vm_compute. split; reflexivity. Qed.
Example residues_composite_modulus :
  rmemb (rmul RAll (rconst 109)) 109 = true /\
  rmemb (rmul RAll (rconst 109)) 1 = false.
Proof. vm_compute. split; reflexivity. Qed.

Example split_negative_residue :
  rleft (rconst (-1)) = RS.RSet [108] /\
  rright (rconst (-1)) = RS.RSet [2388].
Proof. vm_compute. split; reflexivity. Qed.

(* Scaling a full residue set by a factor requires no enumeration of Z_260401. *)
Example split_factor_products :
  rmul RAll (rconst 109) = SplitResidues (RS.RSet [0]) RS.RAll /\
  rmul RAll (rconst 2389) = SplitResidues RS.RAll (RS.RSet [0]).
Proof. vm_compute. split; reflexivity. Qed.

Example split_join_forgets_correlation :
  rmemb (rconst 232) 123 = false /\
  rmemb (rconst 2512) 123 = false /\
  rmemb (rjoin (rconst 232) (rconst 2512)) 123 = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* The product order distinguishes asymmetric empty descriptions from bottom;
   membership still rejects every integer if either component is empty. *)
Example split_empty_component :
  remptyb (SplitResidues (RS.RSet []) RS.RAll) = false /\
  rleb (SplitResidues (RS.RSet []) RS.RAll) (RSet []) = false /\
  rmemb (SplitResidues (RS.RSet []) RS.RAll) 0 = false /\
  rmemb (SplitResidues RS.RAll (RS.RSet [])) 0 = false /\
  rjoin (RSet []) (rconst 7) = rconst 7.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example scalar_intersection_singleton :
  scalar_case {|fi:=IRange (Some 0) (Some 2);fc:=Cong 2 1|} = SSingleton 1.
Proof. vm_compute. reflexivity. Qed.
Example scalar_intersection_empty :
  scalar_case {|fi:=iconst 1;fc:=cconst 0|} = SEmpty.
Proof. vm_compute. reflexivity. Qed.
Example scalar_intersection_unknown :
  scalar_case {|fi:=IRange (Some 0) (Some 2);fc:=Cong 2 0|} = SUnknown.
Proof. vm_compute. reflexivity. Qed.

Definition contradictory_state := FState (fun _ => RAll)
  (fun t => match t with TVar _ => {|fi:=iconst 1;fc:=cconst 0|} | _ => stop end).
Example empty_pointer_load :
  eval_expr example_memory test_vars contradictory_state (EDeref Ptr) = vbottom.
Proof. vm_compute. reflexivity. Qed.
Example empty_pointer_store :
  store_op example_memory test_vars Ptr (EInt 7) contradictory_state = water_bottom.
Proof. vm_compute. reflexivity. Qed.
Example contradictory_true_guard :
  assume_op example_memory test_vars (EVar Ptr) true contradictory_state = water_bottom.
Proof. vm_compute. reflexivity. Qed.

Definition clipped_pointer := FState (fun _ => RAll)
  (fun t => match t with
  | TVar p => if string_dec p Ptr then
      {|fi:=IRange (Some (addr example_memory X-1)) (Some (addr example_memory X+1));
        fc:=cnorm 2 (addr example_memory X)|} else sconst 0
  | _ => stop end).
Example clipped_pointer_store :
  scalar_single (vs (get_var test_vars (store_op example_memory test_vars Ptr (EInt 7) clipped_pointer) X)) = Some 7.
Proof. vm_compute. reflexivity. Qed.
Example canonical_template_count : List.length (all_templates test_vars) = 9%nat.
Proof. vm_compute. reflexivity. Qed.
Example canonical_sum_orientation : sum_template Y X = TSum X Y.
Proof. vm_compute. reflexivity. Qed.

(* Section 4 records limitations; synchronization must not silently remove them. *)
Definition equal_pair := FState (fun _ => RAll)
  (fun t => match t with TDiff _ _ => sconst 0 | _ => stop end).
Example stored_relation_not_read :
  imemb (fi (vs (eval_expr example_memory test_vars equal_pair
    (EAdd (EVar X) (ENeg (EVar Y)))))) 123 = true.
Proof. vm_compute. reflexivity. Qed.
Definition bounded_state := FState (fun _ => RAll)
  (fun _ => {|fi:=IRange (Some (-5)) (Some 5);fc:=ctop|}).
Example comparison_guard_does_not_refine :
  assume_op example_memory test_vars (ELt (EVar X) (EInt 0)) true bounded_state = bounded_state.
Proof. vm_compute. reflexivity. Qed.
Example unresolved_store_forgets :
  store_op example_memory test_vars Ptr (EInt 0) finite_top = water_top.
Proof. vm_compute. reflexivity. Qed.
Example independent_product_components :
  fi (vs (eval_expr example_memory test_vars
    (FState (fun _ => RAll) (fun _ => {|fi:=IRange (Some 0) (Some 10);fc:=Cong 2 1|}))
    (EVar X))) = IRange (Some 0) (Some 10).
Proof. vm_compute. reflexivity. Qed.
Example repeated_nonlinear_operand :
  fi (vs (eval_expr example_memory test_vars
    (FState (fun _ => RAll) (fun _ => {|fi:=IRange (Some (-1)) (Some 1);fc:=ctop|}))
    (EMul (EVar X) (EVar X)))) = IRange (Some (-1)) (Some 1).
Proof. vm_compute. reflexivity. Qed.

Example nested_affine_cancellation :
  eval_expr example_memory test_vars finite_top
    (EAdd (EMul (EAdd (EAdd (EVar X) (ENeg (EVar X))) (EInt 2)) (EVar Y))
      (ENeg (EMul (EInt 2) (EVar Y)))) = vconst 0.
Proof. vm_compute. reflexivity. Qed.

Example affine_cancellation_around_input :
  fc (vs (eval_expr example_memory test_vars finite_top
    (EAdd (EAdd (EVar X) (EMul (EInt 2) ERead)) (ENeg (EVar X))))) = Cong 2 0.
Proof. vm_compute. reflexivity. Qed.

Example bounded_input_descriptor :
  eval_expr example_memory test_vars finite_top ERead = input_value.
Proof. vm_compute. reflexivity. Qed.

Example independent_input_occurrences :
  vmemb (eval_expr example_memory test_vars finite_top (EAdd ERead (ENeg ERead))) 1 = true /\
  linearize example_memory (EMul ERead ERead) = None.
Proof. vm_compute. split;reflexivity. Qed.

Definition mixed_pointer_state := assign_op example_memory test_vars Ptr (EAddr X)
  (assign_op example_memory test_vars X (EInt 7) finite_top).
Example affine_cancellation_around_deref :
  scalar_single (vs (eval_expr example_memory test_vars mixed_pointer_state
    (EAdd (EAdd (EVar Y) (EDeref Ptr)) (ENeg (EVar Y))))) = Some 7.
Proof. vm_compute. reflexivity. Qed.

Definition nonlinear_with_affine_subterm :=
  EMul (EAdd (EVar X) (ENeg (EVar X))) (EMul (EVar Y) (EVar Y)).
Example affine_subterm_in_nonlinear_expression :
  linearize example_memory nonlinear_with_affine_subterm = None /\
  fi (vs (eval_expr example_memory test_vars bounded_state nonlinear_with_affine_subterm)) = iconst 0.
Proof. vm_compute. split;reflexivity. Qed.

Example comparison_affine_difference :
  eval_expr example_memory test_vars finite_top
    (ELt (EVar X) (EAdd (EVar X) (EInt 1))) = vconst 1 /\
  eval_expr example_memory test_vars finite_top (ELt (EVar X) (EVar X)) = vconst 0.
Proof. vm_compute. split;reflexivity. Qed.

Example comparison_interval_bounds :
  eval_expr example_memory test_vars bounded_state (ELt (EVar X) (EInt 6)) = vconst 1 /\
  eval_expr example_memory test_vars bounded_state (ELt (EVar X) (EInt (-5))) = vconst 0.
Proof. vm_compute. split;reflexivity. Qed.

Definition comparison_boundary_state r := FState (fun _ => RAll)
  (fun t => match t with
    | TVar _ => {|fi:=IRange (Some (-1)) (Some 0);fc:=Cong 2 r|}
    | _ => stop end).
Example comparison_congruence_boundary :
  eval_expr example_memory test_vars (comparison_boundary_state 0)
    (ELt (EVar X) (EInt 0)) = vconst 0 /\
  eval_expr example_memory test_vars (comparison_boundary_state 1)
    (ELt (EVar X) (EInt 0)) = vconst 1.
Proof. vm_compute. split;reflexivity. Qed.

Example comparison_empty_or_unknown :
  eval_expr example_memory test_vars contradictory_state (ELt (EVar X) (EInt 0)) = vbottom /\
  eval_expr example_memory test_vars finite_top (ELt (EVar X) (EInt 0)) = bool_value /\
  eval_expr example_memory test_vars finite_top (ELt ERead ERead) = bool_value.
Proof. vm_compute. repeat split;reflexivity. Qed.

Example comparison_recursive_fallback :
  eval_expr example_memory test_vars bounded_state
    (ELt (EMul (EVar X) (EVar X)) (EInt 26)) = vconst 1 /\
  eval_expr example_memory test_vars finite_top
    (ELt (ELt (EVar X) (EAdd (EVar X) (EInt 1))) (EInt 1)) = vconst 0.
Proof. vm_compute. split;reflexivity. Qed.

Example comparison_impossible_branches :
  assume_op example_memory test_vars (ELt (EVar X) (EVar X)) true finite_top = water_bottom /\
  assume_op example_memory test_vars
    (ELt (EVar X) (EAdd (EVar X) (EInt 1))) false finite_top = water_bottom.
Proof. vm_compute. split;reflexivity. Qed.

(* Derived expressions also normalize and evaluate inside other expressions. *)
Example nested_sugar_comparisons :
  map (eval_expr example_memory test_vars finite_top)
    [((EVar X - EInt 1) <= EVar X)%expr;
     ((EVar X - EInt 1) > EVar X)%expr;
     ((EVar X - EInt 1) >= (EVar X - EInt 1))%expr;
     ((EVar X - EInt 1) = EVar X)%expr;
     ((EVar X - EInt 1) <> EVar X)%expr] =
  map vconst [1; 0; 1; 0; 1].
Proof. vm_compute. reflexivity. Qed.

Example nested_sugar_arithmetic :
  eval_expr example_memory test_vars finite_top
    (((EVar X = EVar X) + (EVar X <> EVar X)) * (EInt 7 - EInt 3))%expr =
  vconst 4.
Proof. vm_compute. reflexivity. Qed.

Definition finite_bottom_state := FState (fun _ => RSet []) (fun _ => sbottom).
Example bottom_representation_assignment :
  assign_op example_memory test_vars X (EInt 7) finite_bottom_state = water_bottom.
Proof. vm_compute. reflexivity. Qed.
Example empty_tracking_is_not_unreachable :
  fbottomb [] finite_bottom_state = false.
Proof. vm_compute. reflexivity. Qed.
