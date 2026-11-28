From Stdlib Require Import Lia.
From DAnalyzer.Watermark Require Export OperatorProperty.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions: the descriptor-domain instance and watermark predicates. *)
Definition water_cpo (V : list Var) : CPO.
Proof.
  refine {|carrier:=WaterMemory;le:=water_le V;bottom:=water_bottom;chain_sup:=water_join|}.
  - apply water_le_refl.
  - apply water_le_trans.
  - apply water_bottom_le.
  - intros X HX a Ha. apply water_join_upper,Ha.
  - intros X HX a H. apply water_join_least,H.
Defined.

Section DomainInstance.
Context (M : AddressMap) (V : list Var).
Definition specification_domain : AbstractDomain M.
Proof.
  refine {|memory_cpo:=water_cpo V;alpha:=water_alpha M;gamma:=water_gamma M V;
    unions_sharp:=water_join;assign_sharp:=assign_op M V;store_sharp:=store_op M V;
    assume_sharp:=assume_op M V;target_sharp:=target_op M V|}.
  - apply water_galois.
  - apply water_join_mono.
  - apply water_join_sound.
  - intros x e a b H. apply assign_op_mono,H.
  - intros x e a b H. apply store_op_mono,H.
  - intros e truth a b H. apply assume_op_mono,H.
  - intros e l a b H. apply target_op_mono,H.
  - intros x e a m' [m [v [Hm [He ->]]]]. apply assign_op_sound;assumption.
  - intros x e a m' [m [v [Hm [He ->]]]]. apply store_op_sound;assumption.
  - intros e b a m [Hm [z [He Htruth]]]. eapply assume_op_sound;eauto.
  - intros e l a m [Hm He]. apply target_op_sound;assumption.
Defined.
Definition P1 (m : Memory) := exists x, In x V /\ m(addr M x) mod modulus=123.
Definition P2 (m : Memory) := exists x y, In x V /\ In y V /\ x<>y /\ m(addr M x)+m(addr M y)=123.
Definition excludes_P1 (a : WaterMemory) := forall x, In x V -> ~rmem (residues a x) 123.
Definition excludes_P2 (a : WaterMemory) := forall x y, In x V -> In y V -> x<>y ->
  (~smem (numeric a (sum_template x y)) 123) \/ (~rmem (radd (residues a x) (residues a y)) 123).
End DomainInstance.

(* Properties. *)
Section WatermarkSoundness.
Context (M : AddressMap) (V : list Var).
Theorem excludes_P1_sound a m : water_gamma M V a m -> excludes_P1 V a -> ~P1 M V m.
Proof.
  intros [Hr Hn] Hsafe [x [Hx Hwater]]. apply (Hsafe x Hx).
  pose proof (Hr x Hx) as Hmem. destruct (residues a x);[exact I|].
  cbn [rmem] in *. rewrite Hwater in Hmem. exact Hmem.
Qed.
Theorem excludes_P2_sound a m : water_gamma M V a m -> excludes_P2 V a -> ~P2 M V m.
Proof.
  intros [Hr Hn] Hsafe [x [y [Hx [Hy [Hxy Hsum]]]]].
  destruct (Hsafe x y Hx Hy Hxy) as [Hpair|Hres].
  - apply Hpair. pose proof (Hn (sum_template x y) (@sum_template_tracked V x y Hx Hy Hxy)) as Hp.
    rewrite sum_template_value,Hsum in Hp. exact Hp.
  - apply Hres. rewrite <-Hsum. apply radd_sound;apply Hr;assumption.
Qed.
Context (P : Program).
Local Notation D := (specification_domain M V).
Theorem checked_invariant_absence M0 a0 a :
  subset M0 (water_gamma M V a0) -> @le (state_cpo D) (F_sharp P D a0 a) a ->
  (forall p, excludes_P1 V (a p) /\ excludes_P2 V (a p)) ->
  forall p m, Reach M P M0 (p,m) -> ~P1 M V m /\ ~P2 M V m.
Proof.
  intros Hinit Hclosed Hchecks p m Hreach.
  pose proof (@invariant_sound M P D M0 a0 a Hinit Hclosed (p,m) Hreach) as Hm.
  change (water_gamma M V (a p) m) in Hm. destruct (Hchecks p) as [H1 H2]. split.
  - eapply excludes_P1_sound;eauto.
  - eapply excludes_P2_sound;eauto.
Qed.
Theorem limit_absence M0 :
  (forall p, excludes_P1 V (Reach_sharp P D (water_alpha M M0) p) /\
             excludes_P2 V (Reach_sharp P D (water_alpha M M0) p)) ->
  forall p m, Reach M P M0 (p,m) -> ~P1 M V m /\ ~P2 M V m.
Proof.
  intros Hchecks p m Hreach.
  pose proof (@alpha_reachability_sound M P D M0 (p,m) Hreach) as Hm.
  change (water_gamma M V (Reach_sharp P D (water_alpha M M0) p) m) in Hm.
  destruct (Hchecks p) as [H1 H2]. split;[eapply excludes_P1_sound|eapply excludes_P2_sound];eauto.
Qed.
End WatermarkSoundness.
