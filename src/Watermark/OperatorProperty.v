From Stdlib Require Import Lia Ring Bool.
From DAnalyzer.Watermark Require Export Operators.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Monotonicity and soundness of the practical operators. *)

Lemma scalar_case_correct s : scalar_case_spec s.
Proof.
  destruct s as [i c]. destruct i as [|l u],c as [|d r];
    unfold scalar_case_spec; cbn [scalar_case fi fc];
    try (intro z; unfold smem; cbn; tauto).
  destruct (Z.eqb_spec d 0) as [->|Hd].
  - destruct (imemb (IRange l u) r) eqn:Hr.
    + apply imemb_spec in Hr. intro z. split.
      * intros [_ [q Hq]]. cbn in Hq. lia.
      * intro E. subst. split; [exact Hr|apply cconst_sound].
    + intro z. intros [Hz [q Hq]]. cbn in Hq. assert (z=r) by lia. subst.
      apply imemb_spec in Hz. cbn [fi] in Hz. congruence.
  - assert (Hpos : 0 < Z.abs d) by (pose proof (Z.abs_nonneg d); pose proof (Z.abs_0_iff d); lia).
    destruct l as [l|],u as [u|].
    + cbn. destruct (Z.ltb_spec (align_upper (Z.abs d) r u) (align_lower (Z.abs d) r l)) as [Hempty|Hbounds].
      * intro z. intros [Hi Hc]. apply cmem_abs in Hc.
        pose proof (@align_lower_le (Z.abs d) r l z Hpos (proj1 Hi) Hc).
        pose proof (@align_upper_ge (Z.abs d) r u z Hpos (proj2 Hi) Hc). lia.
      * destruct (Z.eqb_spec (align_lower (Z.abs d) r l) (align_upper (Z.abs d) r u)) as [Heq|Hne].
        -- intro z. split.
           ++ intros [Hi Hc]. apply cmem_abs in Hc.
              pose proof (@align_lower_le (Z.abs d) r l z Hpos (proj1 Hi) Hc).
              pose proof (@align_upper_ge (Z.abs d) r u z Hpos (proj2 Hi) Hc). lia.
           ++ intro E. subst. split.
              ** pose proof (align_lower_bounds r l Hpos).
                 pose proof (align_upper_bounds r u Hpos). cbn. lia.
              ** apply cmem_abs, align_lower_member, Hpos.
        -- exists (align_lower (Z.abs d) r l), (align_upper (Z.abs d) r u).
           pose proof (align_lower_bounds r l Hpos).
           pose proof (align_upper_bounds r u Hpos).
           repeat split; try (cbn; lia);
             apply cmem_abs; [apply align_lower_member|apply align_upper_member]; exact Hpos.
    + exists (align_lower (Z.abs d) r l), (align_lower (Z.abs d) r l + Z.abs d).
      pose proof (align_lower_bounds r l Hpos).
      pose proof (align_lower_member r l Hpos) as Hmem.
      split; [split; [cbn; lia|apply cmem_abs,Hmem]|]. split.
      * split; [cbn; lia|]. apply cmem_abs. destruct Hmem as [q Hq]. exists (q+1). nia.
      * lia.
    + exists (align_upper (Z.abs d) r u - Z.abs d), (align_upper (Z.abs d) r u).
      pose proof (align_upper_bounds r u Hpos).
      pose proof (align_upper_member r u Hpos) as Hmem.
      split.
      * split; [cbn; lia|]. apply cmem_abs. destruct Hmem as [q Hq]. exists (q-1). nia.
      * split; [split; [cbn; lia|apply cmem_abs,Hmem]|lia].
    + exists r,(r+Z.abs d). split; [split; [cbn; tauto|exists 0; ring]|]. split.
      * split; [cbn; tauto|]. apply cmem_abs. exists 1. ring.
      * lia.
Qed.

Lemma scalar_case_mono a b :
  (forall z, smem a z -> smem b z) -> scalar_case_le (scalar_case a) (scalar_case b).
Proof.
  intros Hab. pose proof (scalar_case_correct a) as Ha.
  pose proof (scalar_case_correct b) as Hb.
  unfold scalar_case_spec in Ha,Hb.
  destruct (scalar_case a) as [|x|], (scalar_case b) as [|y|];
    cbn [scalar_case_le] in *; try tauto.
  - apply (Hb x), Hab, (proj2 (Ha x)). reflexivity.
  - apply (proj1 (Hb x)), Hab, (proj2 (Ha x)). reflexivity.
  - destruct Ha as [u [v [Hu [Hv Hne]]]]. apply (Hb u), Hab, Hu.
  - destruct Ha as [u [v [Hu [Hv Hne]]]].
    apply Hne. transitivity y; [apply (proj1 (Hb u)), Hab, Hu|].
    symmetry. apply (proj1 (Hb v)), Hab, Hv.
Qed.

Lemma scalar_case_empty s : scalar_case s=SEmpty -> forall z, ~ smem s z.
Proof. intros H. pose proof (scalar_case_correct s). unfold scalar_case_spec in H0. now rewrite H in H0. Qed.

Lemma scalar_case_single s k : scalar_case s=SSingleton k -> forall z, smem s z <-> z=k.
Proof. intros H. pose proof (scalar_case_correct s). unfold scalar_case_spec in H0. now rewrite H in H0. Qed.

Lemma scalar_single_sound s k z : scalar_single s=Some k -> smem s z -> z=k.
Proof.
  unfold scalar_single. destruct (scalar_case s) eqn:H; try discriminate.
  intros E Hz. inversion E; subst. exact (proj1 (@scalar_case_single s k H z) Hz).
Qed.

Lemma scalar_emptyb_spec s : scalar_emptyb s=true <-> forall z, ~ smem s z.
Proof.
  unfold scalar_emptyb. pose proof (scalar_case_correct s) as Hs.
  unfold scalar_case_spec in Hs. destruct (scalar_case s) as [|k|].
  - split;[intros _;exact Hs|reflexivity].
  - split;[discriminate|]. intro H. exfalso. apply (H k),(proj2 (Hs k)). reflexivity.
  - split;[discriminate|]. intro H. destruct Hs as [x [y [Hx _]]]. exfalso. exact (H x Hx).
Qed.

Lemma scalar_emptyb_down a b : (forall z, smem a z -> smem b z) ->
  scalar_emptyb b=true -> scalar_emptyb a=true.
Proof.
  intros Hab Hb. pose proof (proj1 (scalar_emptyb_spec b) Hb) as Hempty.
  apply (proj2 (scalar_emptyb_spec a)).
  intros z Hz. apply (Hempty z),Hab,Hz.
Qed.

Lemma snegative_spec s z : smem (snegative s) z <-> smem s z /\ z<0.
Proof. unfold snegative,smem. cbn [fi fc]. rewrite imeet_spec. cbn [imem]. intuition lia. Qed.

Lemma snonnegative_spec s z : smem (snonnegative s) z <-> smem s z /\ 0<=z.
Proof. unfold snonnegative,smem. cbn [fi fc]. rewrite imeet_spec. cbn [imem]. intuition lia. Qed.

Lemma snegative_mono a b : scalar_le a b -> scalar_le (snegative a) (snegative b).
Proof.
  intros [Hi Hc]. split;[apply imeet_mono;[exact Hi|intros z Hz;exact Hz]|exact Hc].
Qed.

Lemma snonnegative_mono a b : scalar_le a b -> scalar_le (snonnegative a) (snonnegative b).
Proof.
  intros [Hi Hc]. split;[apply imeet_mono;[exact Hi|intros z Hz;exact Hz]|exact Hc].
Qed.

Lemma compare_zero_sound d x y : vmem d (x + -y) ->
  vmem (compare_zero d) (if Z.ltb x y then 1 else 0).
Proof.
  intros [_ Hd]. unfold compare_zero.
  destruct (scalar_emptyb (snegative (vs d))) eqn:Hn,
           (scalar_emptyb (snonnegative (vs d))) eqn:Hp;
    destruct (Z.ltb_spec x y) as [Hxy|Hxy];
    try apply vconst_sound; try exact (bool_value_sound true); try exact (bool_value_sound false).
  all: exfalso; first
    [ pose proof (proj1 (scalar_emptyb_spec (snegative (vs d))) Hn) as Hempty;
      apply (Hempty (x + -y)); apply snegative_spec; split;[exact Hd|lia]
    | pose proof (proj1 (scalar_emptyb_spec (snonnegative (vs d))) Hp) as Hempty;
      apply (Hempty (x + -y)); apply snonnegative_spec; split;[exact Hd|lia] ].
Qed.

Lemma compare_zero_mono a b : fvalue_le a b -> fvalue_le (compare_zero a) (compare_zero b).
Proof.
  intros [_ Hs].
  assert (Hn : scalar_emptyb (snegative (vs b))=true -> scalar_emptyb (snegative (vs a))=true).
  { apply scalar_emptyb_down,scalar_le_smem,snegative_mono,Hs. }
  assert (Hp : scalar_emptyb (snonnegative (vs b))=true -> scalar_emptyb (snonnegative (vs a))=true).
  { apply scalar_emptyb_down,scalar_le_smem,snonnegative_mono,Hs. }
  unfold compare_zero.
  destruct (scalar_emptyb (snegative (vs a))), (scalar_emptyb (snonnegative (vs a))),
           (scalar_emptyb (snegative (vs b))), (scalar_emptyb (snonnegative (vs b)));
    try (exfalso; specialize (Hn eq_refl); discriminate);
    try (exfalso; specialize (Hp eq_refl); discriminate);
    try apply fvalue_bottom_le; try apply fvalue_le_refl;
    try exact (bool_value_const_le true); try exact (bool_value_const_le false).
Qed.

Lemma fbottomb_state V r n : fbottomb V (FState r n)=true <->
  V<>[] /\ (forall x, In x V -> residues_le (r x) (RSet [])) /\
           (forall t, tracked_template V t -> scalar_le (n t) sbottom).
Proof.
  destruct V as [|x V].
  - cbn [fbottomb]. split;[discriminate|intros [H _];contradiction].
  - change ((forallb (fun y => remptyb (r y)) (x::V) &&
             forallb (fun t => sbottomb (n t)) (all_templates (x::V)) = true) <->
      x::V<>[] /\ (forall y, In y (x::V) -> residues_le (r y) (RSet [])) /\
      (forall t, tracked_template (x::V) t -> scalar_le (n t) sbottom)).
    rewrite Bool.andb_true_iff,!forallb_forall. split.
    + intros [Hr Hn]. split;[discriminate|]. split.
      * intros y Hy. apply remptyb_spec,Hr,Hy.
      * intros t Ht. apply sbottomb_spec,Hn,all_templates_complete,Ht.
    + intros [_ [Hr Hn]]. split.
      * intros y Hy. apply remptyb_spec,Hr,Hy.
      * intros t Ht. apply sbottomb_spec,Hn,all_templates_sound,Ht.
Qed.

Lemma fbottomb_down V a b : water_le V a b -> fbottomb V b=true -> fbottomb V a=true.
Proof.
  destruct a as [r n],b as [s o]. intros [Hr Hn] Hb.
  apply fbottomb_state in Hb. apply fbottomb_state. destruct Hb as [HV [Hs Ho]].
  split;[exact HV|]. split.
  - intros x Hx. eapply residues_le_trans; [apply Hr,Hx|apply Hs,Hx].
  - intros t Ht. eapply scalar_le_trans;[apply Hn,Ht|apply Ho,Ht].
Qed.
Lemma water_top_sound M V m : water_gamma M V water_top m.
Proof. split;intros;[apply rtop_sound|apply stop_sound]. Qed.

Section OperatorSoundness.
Context (M : AddressMap) (V : list Var).
Lemma fbottomb_sound a m : fbottomb V a=true -> water_gamma M V a m -> False.
Proof.
  destruct a as [r n]. rewrite fbottomb_state.
  intros [HV [Hr Hn]] [Hmr Hmn]. destruct V as [|x xs];[contradiction|].
  apply (@rbottom_empty (m (addr M x))).
  eapply residues_le_sound; [apply Hr;left;reflexivity|apply Hmr;left;reflexivity].
Qed.
Lemma get_var_sound a m x : water_gamma M V a m -> vmem (get_var V a x) (m (addr M x)).
Proof.
  intros [Hr Hn]. unfold get_var. destruct (in_dec string_dec x V) as [Hx|Hx].
  - split;[apply Hr,Hx|apply (Hn (TVar x)),Hx].
  - apply vtop_sound.
Qed.

Lemma address_var_sound z xs x : (address_var M) z xs=Some x -> In x xs /\ addr M x=z.
Proof.
  induction xs as [|y xs IH]; cbn; [discriminate|].
  destruct (Z.eqb (addr M y) z) eqn:H.
  - intros E. inversion E; subst. apply Z.eqb_eq in H. auto.
  - intros E. destruct (IH E); auto.
Qed.

Lemma deref_value_sound a m x : (water_gamma M V) a m -> vmem ((deref_value M V) a x) (m (m (addr M x))).
Proof.
  intros Hm. unfold deref_value. destruct (scalar_case (vs ((get_var V) a x))) eqn:Hs.
  - exfalso. eapply scalar_case_empty; [exact Hs|].
    exact (proj2 (@get_var_sound a m x Hm)).
  - pose proof (proj1 (@scalar_case_single _ _ Hs _) (proj2 (@get_var_sound a m x Hm))) as Hp.
    destruct ((address_var M) value V) eqn:Hy; [|apply vtop_sound].
    destruct (address_var_sound _ _ Hy) as [_ Ha]. rewrite Hp, <-Ha. apply get_var_sound,Hm.
  - apply vtop_sound.
Qed.

Lemma add_term_sum m ts x k : (linear_sum M) m (add_term x k ts)=k*m(addr M x)+(linear_sum M) m ts.
Proof.
  induction ts as [|[y j] ts IH]; cbn.
  - destruct (Z.eqb_spec k 0); subst; cbn; ring.
  - destruct (string_dec x y); subst; cbn; rewrite ?IH; try ring.
    destruct (Z.eqb_spec (k+j) 0); cbn; nia.
Qed.

Lemma merge_terms_sum m ts us : (linear_sum M) m (merge_terms ts us)=(linear_sum M) m ts+(linear_sum M) m us.
Proof. induction ts as [|[x k] ts IH]; cbn; [ring|]. rewrite add_term_sum,IH. ring. Qed.

Lemma scale_terms_sum m k ts : (linear_sum M) m (scale_terms k ts)=k*(linear_sum M) m ts.
Proof.
  unfold scale_terms. destruct (Z.eqb_spec k 0); subst; [cbn;ring|].
  induction ts as [|[x j] ts IH]; cbn; [ring|]. rewrite IH. ring.
Qed.

Lemma opaque_sum_app m os ps u v :
  opaque_sum M m os u -> opaque_sum M m ps v -> opaque_sum M m (os++ps) (u+v).
Proof.
  revert u. induction os as [|[o k] os IH]; cbn; intros u Hu Hv.
  - subst u. exact Hv.
  - destruct Hu as [x [w [Hx [Hw ->]]]]. exists x,(w+v).
    split;[exact Hx|]. split;[apply IH;assumption|ring].
Qed.

Lemma opaque_sum_scale m k os z :
  opaque_sum M m os z -> opaque_sum M m (scale_opaque k os) (k*z).
Proof.
  unfold scale_opaque. destruct (Z.eqb_spec k 0) as [->|Hk];[cbn;reflexivity|].
  revert z. induction os as [|[o j] os IH]; cbn; intros z Hz.
  - subst z. ring.
  - destruct Hz as [v [w [Hv [Hw ->]]]]. exists v,(k*w).
    split;[exact Hv|]. split;[apply IH,Hw|ring].
Qed.

Lemma linearize_sound m e z : eval M m e z -> forall l,
  linearize M e=Some l -> affine_eval M m l z.
Proof.
  intros He. induction He; cbn [linearize]; intros l Hl; try discriminate.
  - inversion Hl; subst l. exists 0. split;[reflexivity|cbn;ring].
  - destruct (linearize M a) as [[c ts os]|] eqn:Ha,
             (linearize M b) as [[d us ps]|] eqn:Hb; try discriminate.
    inversion Hl; subst l. destruct (IHHe1 _ eq_refl) as [r [Hr Hu]],
      (IHHe2 _ eq_refl) as [s [Hs Hv]].
    exists (r+s). split;[apply opaque_sum_app;assumption|].
    cbn in Hu,Hv |- *. rewrite merge_terms_sum. lia.
  - destruct (linearize M a) as [[c ts os]|] eqn:Ha,
             (linearize M b) as [[d us ps]|] eqn:Hb; try discriminate.
    destruct (IHHe1 _ eq_refl) as [r [Hr Hu]],
      (IHHe2 _ eq_refl) as [s [Hs Hv]]. cbn in Hr,Hs,Hu,Hv.
    destruct ts as [|[x k] ts],os as [|[o j] os],
             us as [|[y h] us],ps as [|[p i] ps]; cbn in Hl; try discriminate;
      inversion Hl; subst l.
    all: unfold affine_eval; cbn [affine_constant affine_variables affine_opaque];
      rewrite scale_terms_sum.
    all: cbn [opaque_sum] in Hr,Hs.
    all: try (change (r=0) in Hr; subst r; exists (c*s); split;
      [apply opaque_sum_scale;exact Hs|cbn [linear_sum] in Hu,Hv |- *;nia]).
    all: change (s=0) in Hs; subst s; exists (d*r); split;
      [apply opaque_sum_scale;exact Hr|cbn [linear_sum] in Hu,Hv |- *;nia].
  - destruct (linearize M a) as [[c ts os]|] eqn:Ha; try discriminate.
    inversion Hl; subst l. destruct (IHHe _ eq_refl) as [r [Hr Hu]].
    exists ((-1)*r). split;[apply opaque_sum_scale,Hr|].
    cbn [affine_constant affine_variables affine_opaque] in Hu |- *.
    rewrite scale_terms_sum. lia.
  - inversion Hl; subst l. exists 0. split;[reflexivity|].
    change (m(addr M x)=0+(1*m(addr M x)+0)+0). ring.
  - inversion Hl; subst l. exists (m(m(addr M x))). split.
    + cbn [affine_opaque opaque_sum opaque_eval].
      exists (m(m(addr M x))),0. repeat split;ring.
    + change (m(m(addr M x))=0+0+m(m(addr M x))). ring.
  - inversion Hl; subst l. exists 0. split;[reflexivity|cbn;ring].
  - inversion Hl; subst l. exists v. split.
    + cbn [affine_opaque opaque_sum opaque_eval]. exists v,0. repeat split;ring.
    + change (v=0+0+v). ring.
Qed.

Lemma eval_terms_sound a m ts : water_gamma M V a m ->
  vmem (eval_terms V a ts) (linear_sum M m ts).
Proof.
  intros Hm. induction ts as [|[x k] ts IH]; cbn; [apply vconst_sound|].
  destruct (Z.eqb_spec k 0) as [->|Hk].
  - exact IH.
  - apply vadd_sound; [apply vscale_sound,get_var_sound,Hm|exact IH].
Qed.

Lemma eval_opaque_sound a m o z : water_gamma M V a m ->
  opaque_eval M m o z -> vmem (eval_opaque M V a o) z.
Proof.
  intros Hm Ho. destruct o;[apply vtop_sound|].
  cbn in Ho. subst z. apply deref_value_sound,Hm.
Qed.

Lemma eval_opaque_terms_sound a m os base u v : water_gamma M V a m ->
  opaque_sum M m os u -> vmem base v ->
  vmem (eval_opaque_terms M V a os base) (u+v).
Proof.
  intros Hm. revert u. induction os as [|[o k] os IH]; cbn; intros u Hu Hv.
  - subst u. exact Hv.
  - destruct Hu as [x [w [Hx [Hw ->]]]]. destruct (Z.eqb_spec k 0) as [->|Hk].
    + cbn. apply IH;assumption.
    + replace (k*x+w+v) with (k*x+(w+v)) by ring.
      apply vadd_sound;[apply vscale_sound; eapply eval_opaque_sound; eauto|].
      apply IH;assumption.
Qed.

Lemma eval_affine_sound a m l z : water_gamma M V a m ->
  affine_eval M m l z -> vmem (eval_affine M V a l) z.
Proof.
  intros Hm [u [Hu ->]]. unfold eval_affine.
  replace (affine_constant l+linear_sum M m (affine_variables l)+u)
    with (affine_constant l+(u+linear_sum M m (affine_variables l))) by ring.
  apply vadd_sound;[apply vconst_sound|].
  eapply eval_opaque_terms_sound;[exact Hm|exact Hu|apply eval_terms_sound,Hm].
Qed.

Lemma eval_normalized_sound a m e fallback z : water_gamma M V a m ->
  eval M m e z -> vmem fallback z -> vmem (eval_normalized M V a e fallback) z.
Proof.
  intros Hm He Hf. unfold eval_normalized. destruct (linearize M e) eqn:Hl;[|exact Hf].
  eapply eval_affine_sound;[exact Hm|eapply linearize_sound; eauto].
Qed.

Lemma eval_expr_lt a b c : eval_expr M V a (ELt b c) =
  compare_zero (eval_expr M V a (EAdd b (ENeg c))).
Proof. reflexivity. Qed.

Theorem eval_expr_sound a m e z : (water_gamma M V) a m -> eval M m e z -> vmem ((eval_expr M V) a e) z.
Proof.
  revert z. induction e; intros z Hm He; unfold eval_expr; fold ((eval_expr M V) a).
  all: eapply eval_normalized_sound;[exact Hm|exact He|].
  all: inversion He; subst; try apply vconst_sound; try apply get_var_sound;
    try apply deref_value_sound; try apply vtop_sound; try apply bool_value_sound;
    try apply vadd_sound; try apply vmul_sound; try apply vneg_sound; eauto.
  apply compare_zero_sound. eapply eval_normalized_sound;[exact Hm| |].
  - constructor;[eassumption|constructor;eassumption].
  - apply vadd_sound;[eauto|]. eapply eval_normalized_sound;[exact Hm|constructor;eassumption|].
    apply vneg_sound. eauto.
Qed.

Lemma post_template_sound m x e v t : eval M m e v ->
  eval M m (post_template x e t) (template_value M t (update m (addr M x) v)).
Proof.
  intros He. assert (Hr : forall y, eval M m (replaced x e y) (update m (addr M x) v (addr M y))).
  { intros y. unfold replaced. destruct (string_dec y x) as [->|Hne].
    - rewrite update_same. exact He.
    - rewrite update_distinct_variables by congruence. constructor. }
  destruct t; cbn [post_template template_value]; [apply Hr| |].
  - constructor; apply Hr.
  - change (eval M m (EAdd (replaced x e x0) (ENeg (replaced x e y)))
      (update m (addr M x) v (addr M x0) + -update m (addr M x) v (addr M y))).
    constructor; [apply Hr|constructor;apply Hr].
Qed.

Lemma unaffected_value m x v t : affected x t=false ->
  template_value M t (update m (addr M x) v)=template_value M t m.
Proof.
  destruct t; cbn [affected template_value]; rewrite ?Bool.orb_false_iff;
    intros H; repeat rewrite update_distinct_variables; try reflexivity;
    intros E; subst; rewrite String.eqb_refl in H; intuition discriminate.
Qed.

Theorem assign_op_sound x e a m v : water_gamma M V a m -> eval M m e v ->
  water_gamma M V (assign_op M V x e a) (update m (addr M x) v).
Proof.
  intros Hm He. unfold assign_op. destruct (fbottomb V a) eqn:Hbottom.
  { exfalso. eapply fbottomb_sound;eauto. }
  destruct Hm as [Hr Hn]. split.
  - intros y Hy. cbn. destruct (string_dec y x) as [->|Hne].
    + rewrite update_same. apply (proj1 (@eval_expr_sound a m e v (conj Hr Hn) He)).
    + rewrite update_distinct_variables by congruence. apply Hr,Hy.
  - intros t Ht. cbn. destruct (affected x t) eqn:Ha.
    + apply (proj2 (@eval_expr_sound a m (post_template x e t) _ (conj Hr Hn) (@post_template_sound m x e v t He))).
    + rewrite unaffected_value by exact Ha. apply Hn,Ht.
Qed.
Theorem store_op_sound x e a m v : water_gamma M V a m -> eval M m e v ->
  water_gamma M V (store_op M V x e a) (update m (m (addr M x)) v).
Proof.
  intros Hm He. unfold store_op. destruct (fbottomb V a) eqn:Hbottom.
  { exfalso. eapply fbottomb_sound;eauto. }
  destruct (scalar_case (vs (get_var V a x))) as [|z|] eqn:Hp.
  - exfalso. eapply scalar_case_empty;[exact Hp|]. exact (proj2 (@get_var_sound a m x Hm)).
  - pose proof (proj1 (@scalar_case_single _ _ Hp _) (proj2 (@get_var_sound a m x Hm))) as Hptr.
    destruct (address_var M z V) eqn:Hy.
    + destruct (address_var_sound _ _ Hy) as [_ Haddr]. rewrite Hptr,<-Haddr. apply assign_op_sound;assumption.
    + assert (Hnone:forall y, In y V -> addr M y<>z).
      { clear Hm He Hptr Hbottom Hp. induction V as [|w ws IH];cbn in *;[tauto|].
        destruct (Z.eqb (addr M w) z) eqn:Hw;[discriminate|].
        intros y [->|Hin];[apply Z.eqb_neq,Hw|apply IH;assumption]. }
      destruct Hm as [Hr Hn]. split.
      * intros y Hin. rewrite update_other;[apply Hr,Hin|rewrite Hptr;apply Hnone,Hin].
      * intros [y|y w|y w] Ht;cbn [template_value] in *;cbn [tracked_template] in Ht;
          repeat rewrite update_other;try (apply Hn;exact Ht);try (rewrite Hptr;apply Hnone;tauto).
  - apply water_top_sound.
Qed.

Theorem assume_op_sound e b a m z :
  (water_gamma M V) a m -> eval M m e z -> truth b z -> (water_gamma M V) ((assume_op M V) e b a) m.
Proof.
  intros Hm He Ht. pose proof (@eval_expr_sound a m e _ Hm He) as Hz.
  unfold assume_op. destruct b; cbn [truth] in Ht.
  - destruct (scalar_case (vs ((eval_expr M V) a e))) as [|k|] eqn:Hs.
    + exfalso. eapply scalar_case_empty; [exact Hs|exact (proj2 Hz)].
    + pose proof (proj1 (@scalar_case_single _ _ Hs _) (proj2 Hz)) as E. subst z.
      destruct (Z.eqb k 0) eqn:Heq; [apply Z.eqb_eq in Heq;contradiction|exact Hm].
    + exact Hm.
  - subst z. apply vmemb_spec in Hz. rewrite Hz. exact Hm.
Qed.

Theorem target_op_sound e l a m : (water_gamma M V) a m -> eval M m e (Z.of_nat l) -> (water_gamma M V) ((target_op M V) e l a) m.
Proof. intros Hm He. unfold target_op. pose proof (@eval_expr_sound a m e _ Hm He) as Hz. apply vmemb_spec in Hz. rewrite Hz. exact Hm. Qed.
End OperatorSoundness.

Section OperatorMonotonicity.
Context (M : AddressMap) (V : list Var).
Lemma get_var_mono a b x : water_le V a b -> fvalue_le (get_var V a x) (get_var V b x).
Proof.
  intros [Hr Hn]. unfold get_var. destruct (in_dec string_dec x V) as [Hx|Hx].
  - split;[apply Hr,Hx|apply (Hn (TVar x)),Hx].
  - apply fvalue_le_refl.
Qed.

Lemma deref_value_mono a b x : water_le V a b ->
  fvalue_le (deref_value M V a x) (deref_value M V b x).
Proof.
  intro H. pose proof (@get_var_mono a b x H) as Hv.
  pose proof (scalar_case_mono (scalar_le_smem (proj2 Hv))) as Hcase.
  unfold deref_value.
  destruct (scalar_case (vs (get_var V a x))) as [|p|],
           (scalar_case (vs (get_var V b x))) as [|q|];
    cbn [scalar_case_le] in Hcase; try contradiction;
    try apply fvalue_bottom_le; try apply fvalue_le_top.
  subst q. destruct (address_var M p V);[apply get_var_mono,H|apply fvalue_le_refl].
Qed.

Lemma eval_terms_mono a b ts : water_le V a b ->
  fvalue_le (eval_terms V a ts) (eval_terms V b ts).
Proof.
  intro H. induction ts as [|[x k] ts IH]; cbn [eval_terms];[apply fvalue_le_refl|].
  destruct (Z.eqb k 0);[exact IH|].
  apply vadd_mono;[apply vscale_mono,get_var_mono,H|exact IH].
Qed.

Lemma eval_opaque_mono a b o : water_le V a b ->
  fvalue_le (eval_opaque M V a o) (eval_opaque M V b o).
Proof. intro H. destruct o;[apply fvalue_le_refl|apply deref_value_mono,H]. Qed.

Lemma eval_opaque_terms_mono a b os va vb : water_le V a b -> fvalue_le va vb ->
  fvalue_le (eval_opaque_terms M V a os va) (eval_opaque_terms M V b os vb).
Proof.
  intros H Hv. induction os as [|[o k] os IH]; cbn;[exact Hv|].
  destruct (Z.eqb k 0);[exact IH|].
  apply vadd_mono;[apply vscale_mono,eval_opaque_mono,H|exact IH].
Qed.

Lemma eval_affine_mono a b l : water_le V a b ->
  fvalue_le (eval_affine M V a l) (eval_affine M V b l).
Proof.
  intro H. apply vadd_mono;[apply fvalue_le_refl|].
  apply eval_opaque_terms_mono;[exact H|apply eval_terms_mono,H].
Qed.

Lemma eval_normalized_mono a b e va vb : water_le V a b -> fvalue_le va vb ->
  fvalue_le (eval_normalized M V a e va) (eval_normalized M V b e vb).
Proof.
  intros H Hv. unfold eval_normalized. destruct (linearize M e);[apply eval_affine_mono,H|exact Hv].
Qed.

Lemma eval_expr_mono a b e : water_le V a b ->
  fvalue_le (eval_expr M V a e) (eval_expr M V b e).
Proof.
  intro H. induction e; unfold eval_expr; fold (eval_expr M V a) (eval_expr M V b).
  all: apply eval_normalized_mono;[exact H|].
  all: try apply fvalue_le_refl;
    try (apply get_var_mono;exact H);
    try (apply deref_value_mono;exact H);
    try (apply vadd_mono;assumption);
    try (apply vmul_mono;assumption);
    try (apply vneg_mono;assumption).
  apply compare_zero_mono,eval_normalized_mono;[exact H|].
  apply vadd_mono;[assumption|]. apply eval_normalized_mono;[exact H|].
  apply vneg_mono. assumption.
Qed.

Lemma assign_op_mono x e a b : water_le V a b ->
  water_le V (assign_op M V x e a) (assign_op M V x e b).
Proof.
  intro H. pose proof (fun E => @eval_expr_mono a b E H) as Heval.
  unfold assign_op. destruct (fbottomb V a) eqn:Ha;[apply water_bottom_le|].
  destruct (fbottomb V b) eqn:Hb.
  { pose proof (@fbottomb_down V a b H Hb). congruence. }
  destruct H as [Hr Hn]. split.
  - intros y Hy. cbn. destruct (string_dec y x);[exact (proj1 (Heval e))|apply Hr,Hy].
  - intros t Ht. cbn. destruct (affected x t);[exact (proj2 (Heval (post_template x e t)))|apply Hn,Ht].
Qed.
Lemma store_op_mono x e a b : water_le V a b ->
  water_le V (store_op M V x e a) (store_op M V x e b).
Proof.
  intro H. pose proof (@get_var_mono a b x H) as Hv.
  pose proof (scalar_case_mono (scalar_le_smem (proj2 Hv))) as Hcase.
  unfold store_op. destruct (fbottomb V a) eqn:Ha;[apply water_bottom_le|].
  destruct (fbottomb V b) eqn:Hb.
  { pose proof (@fbottomb_down V a b H Hb). congruence. }
  destruct (scalar_case (vs (get_var V a x))) as [|p|],
    (scalar_case (vs (get_var V b x))) as [|q|];cbn [scalar_case_le] in Hcase;
    try contradiction;try apply water_bottom_le;try apply water_le_top.
  subst q. destruct (address_var M p V);[apply assign_op_mono,H|exact H].
Qed.

Lemma assume_op_mono e truth a b : water_le V a b ->
  water_le V (assume_op M V e truth a) (assume_op M V e truth b).
Proof.
  intro H. pose proof (@eval_expr_mono a b e H) as Hv.
  unfold assume_op. destruct truth.
  - pose proof (scalar_case_mono (scalar_le_smem (proj2 Hv))) as Hcase.
    destruct (scalar_case (vs (eval_expr M V a e))) as [|p|],
             (scalar_case (vs (eval_expr M V b e))) as [|q|];
      cbn [scalar_case_le] in Hcase; try contradiction;
      try apply water_bottom_le; try exact H.
    + subst q. destruct (Z.eqb p 0);[apply water_bottom_le|exact H].
    + destruct (Z.eqb p 0);[apply water_bottom_le|exact H].
  - destruct (vmemb (eval_expr M V a e) 0) eqn:Ha,
             (vmemb (eval_expr M V b e) 0) eqn:Hb;
      try exact H; try apply water_bottom_le.
    exfalso. apply vmemb_spec in Ha.
    assert (Ht : vmemb (eval_expr M V b e) 0=true).
    { apply vmemb_spec. eapply fvalue_le_vmem; eauto. }
    congruence.
Qed.

Lemma target_op_mono e l a b : water_le V a b ->
  water_le V (target_op M V e l a) (target_op M V e l b).
Proof.
  intro H. pose proof (@eval_expr_mono a b e H) as Hv.
  unfold target_op.
  destruct (vmemb (eval_expr M V a e) (Z.of_nat l)) eqn:Ha,
           (vmemb (eval_expr M V b e) (Z.of_nat l)) eqn:Hb;
    try exact H; try apply water_bottom_le.
  exfalso. apply vmemb_spec in Ha.
  assert (Ht : vmemb (eval_expr M V b e) (Z.of_nat l)=true).
  { apply vmemb_spec. eapply fvalue_le_vmem; eauto. }
  congruence.
Qed.
End OperatorMonotonicity.

Lemma address_var_complete M xs y : In y xs -> address_var M (addr M y) xs=Some y.
Proof.
  induction xs as [|x xs IH];cbn;[contradiction|]. intro Hy.
  destruct (Z.eqb_spec (addr M x) (addr M y)) as [He|Hne].
  - apply addr_injective in He. subst x. reflexivity.
  - destruct Hy as [->|Hy];[contradiction|apply IH,Hy].
Qed.

Section AssignmentProperties.
Context (M : AddressMap) (V : list Var).
Theorem copy_sum_even a x y : x<>y -> forall z,
  cmem (fc (numeric (assign_op M V y (EVar x) a) (TSum x y))) z -> exists q,z=2*q.
Proof.
  intros Hxy z Hz. unfold assign_op in Hz. destruct (fbottomb V a) eqn:Hbottom.
  - change False in Hz. contradiction.
  - cbn [numeric] in Hz. unfold affected in Hz. rewrite String.eqb_refl,Bool.orb_true_r in Hz.
    unfold post_template,replaced in Hz. destruct (string_dec x y);[contradiction|].
    destruct (string_dec y y);[|contradiction].
    cbn [eval_expr eval_normalized linearize merge_terms add_term] in Hz.
    destruct (string_dec x x);[|contradiction].
    change (cmem (cadd (cconst 0) (cadd (cscale 2 (fc (vs (get_var V a x)))) (cconst 0))) z) in Hz.
    rewrite cadd_zero_left,cadd_zero_right in Hz.
    apply (proj1 (cscale_exact 2 (fc (vs (get_var V a x))) z)) in Hz.
    destruct Hz as [q [Hq He]]. exists q. exact He.
Qed.
Lemma assign_const_residue a x c z :
  rmem (residues (assign_op M V x (EInt c) a) x) z -> z mod modulus=c mod modulus.
Proof.
  intro Hr. unfold assign_op in Hr. destruct (fbottomb V a) eqn:Hbottom.
  - exfalso. exact (rbottom_empty Hr).
  - cbn [residues] in Hr. destruct (string_dec x x);[|contradiction].
    change (rmem (radd (rconst c) (rconst 0)) z) in Hr.
    apply radd_exact in Hr. destruct Hr as [u [v [Hu [Hv He]]]].
    apply rconst_exact in Hu,Hv. change (v mod modulus=0) in Hv.
    rewrite Z.add_mod,Hu,Hv,Z.add_0_r,Z.mod_mod in He by (pose proof modulus_positive;lia).
    exact He.
Qed.
End AssignmentProperties.

Lemma store_empty M V a x e : scalar_case (vs (get_var V a x))=SEmpty ->
  store_op M V x e a=water_bottom.
Proof. intro H. unfold store_op. rewrite H. destruct (fbottomb V a);reflexivity. Qed.
Lemma store_unknown M V a x e : fbottomb V a=false ->
  scalar_case (vs (get_var V a x))=SUnknown -> store_op M V x e a=water_top.
Proof. intros Hb Hp. unfold store_op. rewrite Hb,Hp. reflexivity. Qed.
Lemma store_untracked M V a x e p : fbottomb V a=false ->
  scalar_case (vs (get_var V a x))=SSingleton p -> address_var M p V=None -> store_op M V x e a=a.
Proof. intros Hb Hp Ha. unfold store_op. rewrite Hb,Hp,Ha. reflexivity. Qed.
Lemma store_tracked M V a x e y : In y V ->
  scalar_case (vs (get_var V a x))=SSingleton (addr M y) ->
  store_op M V x e a=assign_op M V y e a.
Proof.
  intros Hy Hp. unfold store_op. rewrite Hp,address_var_complete by exact Hy.
  destruct (fbottomb V a) eqn:Hb;[unfold assign_op;rewrite Hb;reflexivity|reflexivity].
Qed.
