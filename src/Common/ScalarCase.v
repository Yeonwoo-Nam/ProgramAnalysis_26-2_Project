(* Shared scalar classification, comparison, and constructive proofs. *)
From DAnalyzer.Common Require Export Numeric.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

Inductive ScalarCase := SEmpty | SSingleton (value : Z) | SUnknown.

Definition scalar_case (s : Scalar) : ScalarCase :=
  match fi s,fc s with
  | IEmpty,_ | _,CEmpty => SEmpty
  | IRange l u,Cong d r =>
    if Z.eqb d 0 then
      if imemb (IRange l u) r then SSingleton r else SEmpty
    else match l,u with
      | Some l,Some u =>
        let first := align_lower (Z.abs d) r l in
        let last := align_upper (Z.abs d) r u in
        if Z.ltb last first then SEmpty else
        if Z.eqb first last then SSingleton first else SUnknown
      | _,_ => SUnknown
      end
  end.

Definition scalar_case_spec s :=
  match scalar_case s with
  | SEmpty => forall z, ~ smem s z
  | SSingleton k => forall z, smem s z <-> z=k
  | SUnknown => exists x y, smem s x /\ smem s y /\ x<>y
  end.

Definition scalar_case_le a b := match a,b with
  | SEmpty,_ | _,SUnknown => True
  | SSingleton x,SSingleton y => x=y
  | _,_ => False
  end.

Definition scalar_single s := match scalar_case s with SSingleton k => Some k | _ => None end.

Definition scalar_emptyb s := match scalar_case s with SEmpty => true | _ => false end.

Definition snegative s :=
  {|fi:=imeet (fi s) (IRange None (Some (-1)));fc:=fc s|}.

Definition snonnegative s :=
  {|fi:=imeet (fi s) (IRange (Some 0) None);fc:=fc s|}.

Definition compare_zero d :=
  match scalar_emptyb (snegative (vs d)),scalar_emptyb (snonnegative (vs d)) with
  | true,true => vbottom | false,true => vconst 1
  | true,false => vconst 0 | false,false => bool_value end.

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

