From Stdlib Require Import Lia.
From DAnalyzer.Project12.Watermark Require Import Domain.
From DAnalyzer.Project12.Examples Require Import Examples.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

Example negative_residue : (-1) mod modulus=260400.
Proof. reflexivity. Qed.
Example copied_pair_cannot_sum_to_123 M V a x y : x<>y ->
  ~smem (numeric (assign_sharp (specification_domain M V) y (EVar x) a) (TSum x y)) 123.
Proof.
  intros Hxy [_ Hc]. destruct (@copy_sum_even M V a x y Hxy 123 Hc) as [q Hq]. lia.
Qed.
Example aliased_store_updates_target M V a p y : In y V ->
  scalar_case (vs (get_var V a p))=SSingleton (addr M y) ->
  forall z, rmem (residues (store_sharp (specification_domain M V) p (EInt 7) a) y) z -> z mod modulus=7.
Proof.
  intros Hy Hptr z Hz. change (rmem (residues (store_op M V p (EInt 7) a) y) z) in Hz.
  rewrite (store_tracked M V a p (EInt 7) y Hy Hptr) in Hz.
  exact (@assign_const_residue M V a y 7 z Hz).
Qed.
Example two_reads_can_be_odd M V : In X V ->
  smem (numeric (assign_sharp (specification_domain M V) X (EAdd ERead ERead)
    (water_alpha M (fun m => m=(fun _ => 0)))) (TVar X)) 249.
Proof.
  intro HX. assert (Hm:water_gamma M V
    (assign_sharp (specification_domain M V) X (EAdd ERead ERead)
      (water_alpha M (fun m => m=(fun _ => 0))))
    (update (fun _ => 0) (addr M X) 249)).
  { apply (assign_sound (specification_domain M V)). exists (fun _ => 0),249.
    split;[apply water_covers;reflexivity|]. split;[|reflexivity].
    replace 249 with (124+125) by lia. constructor; constructor;
      unfold input_range, input_lower, input_upper; lia. }
  pose proof (proj2 Hm (TVar X) HX) as Hx.
  unfold template_value in Hx. rewrite update_same in Hx. exact Hx.
Qed.

Definition zero_summary : WaterMemory := FState (fun _ => rconst 0)
  (fun t => match t with TVar _ => sconst 0 | _ => stop end).
Lemma zero_summary_gamma M V m : water_gamma M V zero_summary m <->
  forall x, In x V -> m(addr M x)=0.
Proof.
  split.
  - intros [_ H] x Hx. apply scalar_const_exact,(H (TVar x)),Hx.
  - intro H. split.
    + intros x Hx. rewrite H by exact Hx. apply rconst_sound.
    + intros [x|x y|x y] Ht;[apply scalar_const_exact,H,Ht|apply stop_sound|apply stop_sound].
Qed.
Lemma zero_summary_checks V : excludes_P1 V zero_summary /\ excludes_P2 V zero_summary.
Proof.
  split.
  - intros x Hx H. change (rmem (rconst 0) 123) in H. apply rmemb_spec in H. vm_compute in H. discriminate.
  - intros x y Hx Hy Hxy. right. intro H.
    change (rmem (radd (rconst 0) (rconst 0)) 123) in H. apply rmemb_spec in H. vm_compute in H. discriminate.
Qed.
Definition zero_program : Program.
Proof. refine {|root:=CAssign 0 X (EInt 0)|}. repeat constructor. intros H;inversion H. Defined.
Lemma zero_summary_not_bottom V : fbottomb V zero_summary=false.
Proof. destruct V;reflexivity. Qed.
Lemma zero_assignment_stable M V :
  water_le V (assign_sharp (specification_domain M V) X (EInt 0) zero_summary) zero_summary.
Proof.
  change (water_le V (assign_op M V X (EInt 0) zero_summary) zero_summary).
  unfold assign_op. rewrite zero_summary_not_bottom. split.
  - intros y Hy. cbn. destruct (string_dec y X);apply residues_le_refl.
  - intros [y|y z|y z] Ht;try apply fscalar_le_top.
    cbn [numeric affected]. destruct (String.eqb X y) eqn:Hxy.
    + apply String.eqb_eq in Hxy. subst y. unfold post_template,replaced.
      destruct (string_dec X X);[apply scalar_le_refl|contradiction].
    + apply scalar_le_refl.
Qed.
Lemma zero_invariant_closed M V : @le (state_cpo (specification_domain M V))
  (F_sharp zero_program (specification_domain M V) zero_summary (fun _ => zero_summary)) (fun _ => zero_summary).
Proof.
  intros p. apply water_join_least. intros b [-> | ->].
  - unfold initial_sharp. destruct (point_eq_dec p (entry zero_program));
      [apply (@le_refl (water_cpo V))|apply (@bottom_le (water_cpo V))].
  - apply water_join_least. intros b [q Hlocal]. inversion Hlocal;subst;
      match goal with H:command_at zero_program ?l=Some _ |- _ =>
        destruct l;cbn [command_at lookup lookup_cmd zero_program] in H;inversion H;subst end.
    apply zero_assignment_stable.
Qed.
Theorem zero_program_has_no_watermark M V : forall p m,
  Reach M zero_program (fun m => forall x, In x V -> m(addr M x)=0) (p,m) ->
  ~P1 M V m /\ ~P2 M V m.
Proof.
  eapply checked_invariant_absence with (a0:=zero_summary) (a:=fun _ => zero_summary).
  - intros m Hm. apply zero_summary_gamma,Hm.
  - apply zero_invariant_closed.
  - intros p. apply zero_summary_checks.
Qed.

(* Record-level checks preserve the practical operators' precision limits. *)
Example comparison_guard_keeps_summary M V a e f :
  vmem (eval_expr M V a (ELt e f)) 1 ->
  assume_sharp (specification_domain M V) (ELt e f) true a=a.
Proof.
  intro Htrue. change (assume_op M V (ELt e f) true a=a). unfold assume_op.
  destruct (scalar_case (vs (eval_expr M V a (ELt e f)))) eqn:Hs.
  - exfalso. eapply scalar_case_empty;[exact Hs|exact (proj2 Htrue)].
  - pose proof (proj1 (@scalar_case_single _ _ Hs 1) (proj2 Htrue)) as Hvalue.
    subst value. reflexivity.
  - reflexivity.
Qed.
Example empty_pointer_store_is_bottom M V a x e :
  scalar_case (vs (get_var V a x))=SEmpty ->
  store_sharp (specification_domain M V) x e a=water_bottom.
Proof. apply store_empty. Qed.
Example unknown_pointer_store_forgets M V a x e : fbottomb V a=false ->
  scalar_case (vs (get_var V a x))=SUnknown ->
  store_sharp (specification_domain M V) x e a=water_top.
Proof. apply store_unknown. Qed.
Example exact_untracked_store_keeps_summary M V a x e p : fbottomb V a=false ->
  scalar_case (vs (get_var V a x))=SSingleton p -> address_var M p V=None ->
  store_sharp (specification_domain M V) x e a=a.
Proof. apply store_untracked. Qed.
