From Stdlib Require Import Lia Ring Bool Znumtheory ClassicalEpsilon Wf_nat.
From DAnalyzer.Abstract Require Export TransitionSound.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Section 1: descriptor domains, abstraction, and concretization. *)

(* Definitions. *)

Definition modulus : Z := 260401.

Inductive FInterval := IEmpty | IRange (lower upper : option Z).

Definition imem (i : FInterval) (z : Z) : Prop :=
  match i with IEmpty => False | IRange l u =>
    (match l with None => True | Some x => x <= z end) /\
    (match u with None => True | Some x => z <= x end) end.

Definition itop := IRange None None.

Definition inormalize i := match i with
  | IRange (Some l) (Some u) => if Z.leb l u then i else IEmpty
  | _ => i end.

Definition imemb i z : bool := match i with IEmpty => false | IRange l u =>
  (match l with None => true | Some x => Z.leb x z end) &&
  (match u with None => true | Some x => Z.leb z x end) end.

Definition lower_le a b := match a,b with
  | None,_ => true | Some _,None => false | Some x,Some y => Z.leb x y end.

Definition upper_le a b := match a,b with
  | _,None => true | None,Some _ => false | Some x,Some y => Z.leb x y end.

Definition ileb i j := match i,j with
  | IEmpty,_ => true | _,IEmpty => false
  | IRange l u,IRange l' u' => lower_le l' l && upper_le u u' end.

Inductive FCongruence := CEmpty | Cong (step offset : Z).

Definition cmem c z := match c with CEmpty => False | Cong d r => exists q, z=d*q+r end.

Definition cnorm d r :=
  let g := Z.abs d in Cong g (if Z.eqb g 0 then r else r mod g).

Definition cnormalize c := match c with CEmpty => CEmpty | Cong d r => cnorm d r end.

Definition ctop := Cong 1 0.

Definition dividesb d z := if Z.eqb d 0 then Z.eqb z 0 else Z.eqb (z mod d) 0.

Definition cmemb c z := match c with CEmpty => false | Cong d r => dividesb d (z-r) end.

Definition cleb c c' := match c,c' with
  | CEmpty,_ => true | _,CEmpty => false
  | Cong d r,Cong e s => dividesb e d && dividesb e (r-s) end.

Inductive Residues := RAll | RSet (elements : list Z).

Definition rmem R z := match R with RAll => True | RSet xs => In (z mod modulus) xs end.

Definition canonical_residueb r := Z.leb 0 r && Z.ltb r modulus.

Definition residue_elements R := match R with
  | RAll => map Z.of_nat (seq 0 (Z.to_nat modulus))
  | RSet xs => filter canonical_residueb xs
  end.

Definition rmemb R z := match R with RAll => true | RSet xs => existsb (Z.eqb (z mod modulus)) xs end.

Definition rleb R S := match R,S with
  | _,RAll => true | RAll,_ => false
  | RSet xs,RSet ys => forallb (fun x => existsb (Z.eqb x) ys) xs end.

Record Scalar := { fi : FInterval; fc : FCongruence }.

Definition smem s z := imem (fi s) z /\ cmem (fc s) z.

Definition sbottom := {|fi:=IEmpty;fc:=CEmpty|}.

Definition stop := {|fi:=itop;fc:=ctop|}.

Definition smemb a z := imemb (fi a) z && cmemb (fc a) z.

Definition sleb a b := ileb (fi a) (fi b) && cleb (fc a) (fc b).

Record FValue := { vr : Residues; vs : Scalar }.

Definition vmem v z := rmem (vr v) z /\ smem (vs v) z.

Definition vbottom := {|vr:=RSet [];vs:=sbottom|}.

Definition vtop := {|vr:=RAll;vs:=stop|}.

Definition vmemb a z := rmemb (vr a) z && smemb (vs a) z.

Definition iemptyb i := match inormalize i with IEmpty => true | _ => false end.

Definition cemptyb c := match c with CEmpty => true | _ => false end.

Definition remptyb R := match R with RAll => false | RSet xs =>
  match residue_elements (RSet xs) with [] => true | _ => false end end.

Definition sbottomb s := iemptyb (fi s) && cemptyb (fc s).

Definition interval_le i j := forall z, imem i z -> imem j z.

Definition congruence_le c e := forall z, cmem c z -> cmem e z.

Definition residues_le R S := forall z, rmem R z -> rmem S z.

Definition scalar_le a b := interval_le (fi a) (fi b) /\ congruence_le (fc a) (fc b).

Definition fvalue_le a b := residues_le (vr a) (vr b) /\ scalar_le (vs a) (vs b).

Definition interval_valid i := match i with
  | IRange (Some l) (Some u) => l<=u | _ => True end.

Inductive Template := TVar (x : Var) | TSum (x y : Var) | TDiff (x y : Var).

Definition template_value (M : AddressMap) (t : Template) (m : Memory) : Z :=
  match t with
  | TVar x => m (addr M x)
  | TSum x y => m (addr M x) + m (addr M y)
  | TDiff x y => m (addr M x) - m (addr M y)
  end.

Definition sum_template x y :=
  match String.compare x y with Gt => TSum y x | _ => TSum x y end.

Definition tracked_template (V : list Var) (t : Template) : Prop :=
  match t with
  | TVar x => In x V
  | TSum x y | TDiff x y => In x V /\ In y V /\ String.compare x y = Lt
  end.

Definition all_templates (V : list Var) := map TVar V ++
  flat_map (fun x => flat_map (fun y => match String.compare x y with Lt => [TSum x y;TDiff x y] | _ => [] end) V) V.

Record WaterMemory := FState {
  residues : Var -> Residues;
  numeric : Template -> Scalar
}.
Definition water_bottom := FState (fun _ => RSet []) (fun _ => sbottom).
Definition water_top := FState (fun _ => RAll) (fun _ => stop).
Definition water_le V a b :=
  (forall x, In x V -> residues_le (residues a x) (residues b x)) /\
  (forall t, tracked_template V t -> scalar_le (numeric a t) (numeric b t)).
Definition water_gamma M V a : set Memory := fun m =>
  (forall x, In x V -> rmem (residues a x) (m (addr M x))) /\
  (forall t, tracked_template V t -> smem (numeric a t) (template_value M t m)).
Definition fbottomb V a := match V with [] => false | _ =>
  forallb (fun x => remptyb (residues a x)) V &&
  forallb (fun t => sbottomb (numeric a t)) (all_templates V) end.

Definition congruence_valid c := match c with
  | CEmpty => True
  | Cong d r => 0<=d /\ (d=0 \/ 0<=r<d)
  end.
Definition interval_alpha_spec (X : set Z) i := interval_valid i /\
  (forall z, X z -> imem i z) /\
  (forall j, (forall z, X z -> imem j z) -> interval_le i j).
Definition congruence_alpha_spec (X : set Z) c := congruence_valid c /\
  (forall z, X z -> cmem c z) /\
  (forall d, (forall z, X z -> cmem d z) -> congruence_le c d).

(* Classical selection is needed only for abstraction of arbitrary predicates. *)
Definition interval_alpha (X : set Z) : FInterval :=
  epsilon (inhabits IEmpty) (interval_alpha_spec X).
Definition congruence_alpha (X : set Z) : FCongruence :=
  epsilon (inhabits CEmpty) (congruence_alpha_spec X).
Definition residues_alpha (X : set Z) : Residues := RSet
  (filter (fun r => if excluded_middle_informative (exists z, X z /\ z mod modulus=r)
                   then true else false) (residue_elements RAll)).
Definition scalar_alpha (X : set Z) : Scalar :=
  {|fi:=interval_alpha X;fc:=congruence_alpha X|}.
Definition scalar_gamma (s : Scalar) : set Z := smem s.
Definition scalar_join (X : set Scalar) : Scalar :=
  {|fi:=interval_alpha (fun z => exists s, X s /\ imem (fi s) z);
    fc:=congruence_alpha (fun z => exists s, X s /\ cmem (fc s) z)|}.
Definition water_alpha M (X : set Memory) : WaterMemory := FState
  (fun x => residues_alpha (fun z => exists m, X m /\ z=m(addr M x)))
  (fun t => scalar_alpha (fun z => exists m, X m /\ z=template_value M t m)).
Definition water_join (X : set WaterMemory) : WaterMemory := FState
  (fun x => residues_alpha (fun z => exists a, X a /\ rmem (residues a x) z))
  (fun t => scalar_join (fun s => exists a, X a /\ s=numeric a t)).

(* Properties. *)

Lemma modulus_positive : 0 < modulus. Proof. reflexivity. Qed.

Lemma sum_template_value M x y m :
  template_value M (sum_template x y) m = m (addr M x) + m (addr M y).
Proof. unfold sum_template. destruct (String.compare x y); cbn; lia. Qed.

Lemma sum_template_tracked V x y :
  In x V -> In y V -> x<>y -> tracked_template V (sum_template x y).
Proof.
  intros Hx Hy Hxy. unfold sum_template.
  destruct (String.compare x y) eqn:H; cbn [tracked_template].
  - apply String.compare_eq_iff in H. contradiction.
  - repeat split; assumption.
  - repeat split; try assumption. rewrite String.compare_antisym,H. reflexivity.
Qed.

Lemma all_templates_complete V t : tracked_template V t -> In t (all_templates V).
Proof.
  destruct t as [x|x y|x y]; unfold all_templates; intros Ht; apply in_app_iff.
  - left. apply in_map,Ht.
  - right. destruct Ht as [Hx [Hy Hxy]]. apply in_flat_map. exists x. split; [exact Hx|].
    apply in_flat_map. exists y. split; [exact Hy|]. rewrite Hxy. cbn; auto.
  - right. destruct Ht as [Hx [Hy Hxy]]. apply in_flat_map. exists x. split; [exact Hx|].
    apply in_flat_map. exists y. split; [exact Hy|]. rewrite Hxy. cbn; auto.
Qed.

Lemma all_templates_sound V t : In t (all_templates V) -> tracked_template V t.
Proof.
  unfold all_templates. rewrite in_app_iff. intros [H|H].
  - apply in_map_iff in H. destruct H as [x [<- Hx]]. exact Hx.
  - apply in_flat_map in H. destruct H as [x [Hx H]].
    apply in_flat_map in H. destruct H as [y [Hy H]].
    destruct (String.compare x y) eqn:Hxy; cbn in H; try contradiction.
    destruct H as [<-|[<-|[]]]; repeat split;assumption.
Qed.

Lemma cmem_divide d r z : cmem (Cong d r) z <-> (d | z-r).
Proof. unfold cmem, Z.divide. split; intros [q H]; exists q; nia. Qed.

Lemma cnorm_spec d r z : cmem (cnorm d r) z <-> cmem (Cong d r) z.
Proof.
  unfold cnorm. destruct (Z.eqb_spec (Z.abs d) 0) as [Hz|Hz].
  - assert (d=0) by (apply Z.abs_0_iff;exact Hz). subst. reflexivity.
  - rewrite !cmem_divide, <- (Z.divide_abs_l d (z-r)).
    pose proof (Z.div_mod r (Z.abs d) Hz).
    split; intros [q Hq]; [exists (q-r/Z.abs d)|exists (q+r/Z.abs d)]; nia.
Qed.

Lemma residue_elements_spec R r :
  In r (residue_elements R) <-> 0 <= r < modulus /\ rmem R r.
Proof.
  destruct R as [|xs]; cbn [residue_elements rmem].
  - rewrite in_map_iff. split.
    + intros [n [<- Hn]]. apply in_seq in Hn.
      pose proof (Z2Nat.id modulus ltac:(pose proof modulus_positive; lia)).
      split; [lia|tauto].
    + intros [Hr _]. exists (Z.to_nat r). split; [apply Z2Nat.id; lia|].
      apply in_seq. pose proof (Z2Nat.id r ltac:(lia)).
      pose proof (Z2Nat.id modulus ltac:(pose proof modulus_positive; lia)). lia.
  - rewrite filter_In. unfold canonical_residueb.
    rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. split.
    + intros [Hin Hr]. split; [exact Hr|]. now rewrite Z.mod_small by lia.
    + intros [Hr Hin]. rewrite Z.mod_small in Hin by lia. tauto.
Qed.

Lemma residue_elements_member R z : rmem R z -> In (z mod modulus) (residue_elements R).
Proof.
  intro Hz. apply residue_elements_spec. split; [apply Z.mod_pos_bound, modulus_positive|].
  destruct R; cbn in *; [tauto|]. now rewrite Z.mod_mod by (pose proof modulus_positive; lia).
Qed.

Lemma rmem_mod R z : rmem R (z mod modulus) <-> rmem R z.
Proof. destruct R; cbn; [tauto|]. rewrite Z.mod_mod by (pose proof modulus_positive;lia). tauto. Qed.

Lemma bounded_Z_max (P : Z -> Prop) B :
  (exists x, P x) -> (forall x, P x -> x<=B) ->
  exists m, P m /\ forall x, P x -> x<=m.
Proof.
  intros [x Hx] Hbound.
  assert (H:forall n y, Z.to_nat (B-y)=n -> P y -> exists m, P m /\ forall z, P z -> z<=m).
  { intro n. induction n using lt_wf_ind. intros y Hy HP.
    destruct (classic (exists z, P z /\ y<z)) as [[z [Hz Hyz]]|Hnone].
    - assert (Hlt:(Z.to_nat (B-z)<n)%nat).
      { rewrite <-Hy. apply Z2Nat.inj_lt;pose proof (Hbound y HP);pose proof (Hbound z Hz);lia. }
      exact (H _ Hlt z eq_refl Hz).
    - exists y. split;[exact HP|]. intros z Hz. destruct (Z_le_gt_dec z y);[assumption|].
      exfalso. apply Hnone. exists z;split;[exact Hz|lia]. }
  exact (H _ x eq_refl Hx).
Qed.
Lemma bounded_Z_min (P : Z -> Prop) B :
  (exists x, P x) -> (forall x, P x -> B<=x) ->
  exists m, P m /\ forall x, P x -> m<=x.
Proof.
  intros [x Hx] Hbound.
  destruct (@bounded_Z_max (fun z => P (-z)) (-B)) as [m [Hm Hmax]].
  - exists (-x). replace (- -x) with x by ring. exact Hx.
  - intros z Hz. specialize (Hbound (-z) Hz). lia.
  - exists (-m). split;[exact Hm|]. intros z Hz.
    assert (P (- -z)) by (replace (- -z) with z by ring;exact Hz).
    specialize (Hmax (-z) H). lia.
Qed.
Lemma interval_alpha_exists (X : set Z) : exists i, interval_alpha_spec X i.
Proof.
  destruct (classic (exists z, X z)) as [[w Hw]|Hempty].
  - assert (HL:exists l:option Z,
      (forall z, X z -> match l with Some a => a<=z | None => True end) /\
      (forall a, (forall z, X z -> a<=z) -> match l with Some b => a<=b | None => False end)).
    { destruct (classic (exists a, forall z, X z -> a<=z)) as [[a Ha]|Hnone].
      - destruct (@bounded_Z_min X a (ex_intro _ w Hw) Ha) as [l [Hl Hmin]].
        exists (Some l). split;[exact Hmin|intros b Hb;apply Hb,Hl].
      - exists None. split;[intros;exact I|intros a Ha;apply Hnone;exists a;exact Ha]. }
    assert (HU:exists u:option Z,
      (forall z, X z -> match u with Some a => z<=a | None => True end) /\
      (forall a, (forall z, X z -> z<=a) -> match u with Some b => b<=a | None => False end)).
    { destruct (classic (exists a, forall z, X z -> z<=a)) as [[a Ha]|Hnone].
      - destruct (@bounded_Z_max X a (ex_intro _ w Hw) Ha) as [u [Hu Hmax]].
        exists (Some u). split;[exact Hmax|intros b Hb;apply Hb,Hu].
      - exists None. split;[intros;exact I|intros a Ha;apply Hnone;exists a;exact Ha]. }
    destruct HL as [l [Hl Hleast]],HU as [u [Hu Hgreatest]].
    exists (IRange l u). split.
    + destruct l as [l|],u as [u|];cbn;try exact I.
      specialize (Hl w Hw). specialize (Hu w Hw). lia.
    + split;[intros z Hz;split;[apply Hl,Hz|apply Hu,Hz]|].
      intros j Hj z Hz. destruct j as [|a b];[exact (Hj w Hw)|].
      destruct Hz as [Hzl Hzu]. split.
      * destruct a as [a|];[|exact I].
        specialize (Hleast a (fun v Hv => proj1 (Hj v Hv))).
        destruct l;cbn in *;[lia|contradiction].
      * destruct b as [b|];[|exact I].
        specialize (Hgreatest b (fun v Hv => proj2 (Hj v Hv))).
        destruct u;cbn in *;[lia|contradiction].
  - exists IEmpty. split;[exact I|]. split.
    + intros z Hz. exfalso. apply Hempty. exists z;exact Hz.
    + intros j Hj z Hz;contradiction.
Qed.
Lemma cnorm_valid d r : congruence_valid (cnorm d r).
Proof.
  unfold cnorm. destruct (Z.eqb_spec (Z.abs d) 0) as [Hz|Hz].
  - cbn. split;[apply Z.abs_nonneg|left;exact Hz].
  - split;[apply Z.abs_nonneg|right]. apply Z.mod_pos_bound.
    pose proof (Z.abs_nonneg d). lia.
Qed.
Lemma congruence_alpha_exists (X : set Z) : exists c, congruence_alpha_spec X c.
Proof.
  destruct (classic (exists z, X z)) as [[w Hw]|Hempty].
  - destruct (classic (forall z, X z -> z=w)) as [Hsingle|Hmany].
    + exists (Cong 0 w). split;[split;[lia|left;reflexivity]|]. split.
      * intros z Hz. exists 0. specialize (Hsingle z Hz). cbn;lia.
      * intros c Hc z [q Hq]. cbn in Hq. assert (z=w) by lia. subst z. apply Hc,Hw.
    + assert (Hpair:exists v, X v /\ v<>w).
      { apply NNPP. intro H. apply Hmany. intros z Hz. apply NNPP. intro Hne. apply H. exists z;auto. }
      destruct Hpair as [v [Hv Hvw]].
      set (common:=fun d:Z => 0<d /\ forall z, X z -> (d | z-w)).
      assert (Hinh:exists d,common d).
      { exists 1. split;[lia|intros z Hz;exists (z-w);ring]. }
      assert (Hbound:forall d,common d -> d<=Z.abs (v-w)).
      { intros d [Hd Hdiv]. pose proof (Zdivide_bounds d (v-w) (Hdiv v Hv) ltac:(lia)).
        rewrite Z.abs_eq in H by lia. exact H. }
      destruct (@bounded_Z_max common (Z.abs (v-w)) Hinh Hbound) as [d [[Hd Hdiv] Hmax]].
      exists (cnorm d w). split;[apply cnorm_valid|]. split.
      * intros z Hz. apply (proj2 (cnorm_spec d w z)). destruct (Hdiv z Hz) as [q Hq]. exists q. cbn;lia.
      * intros c Hc z Hz. apply (proj1 (cnorm_spec d w z)) in Hz. destruct Hz as [q Hq].
        destruct c as [|e r];[exact (Hc w Hw)|].
        destruct (Hc w Hw) as [k Hk].
        assert (He:e<>0).
        { intro He. subst e. destruct (Hc v Hv) as [j Hj]. cbn in Hk,Hj. lia. }
        assert (Habs:0<Z.abs e) by (apply Z.abs_pos;exact He).
        assert (Hec:common (Z.abs e)).
        { split;[exact Habs|]. intros t Ht. apply Z.divide_abs_l.
          destruct (Hc t Ht) as [j Hj]. exists (j-k). cbn in Hk,Hj. nia. }
        assert (Hlcm:common (Z.lcm d (Z.abs e))).
        { split.
          - pose proof (Z.lcm_nonneg d (Z.abs e)).
            assert (Z.lcm d (Z.abs e)<>0).
            { intro Hzero. apply Z.lcm_eq_0 in Hzero. destruct Hzero;lia. } lia.
          - intros t Ht. apply Z.lcm_least;[apply Hdiv,Ht|apply (proj2 Hec),Ht]. }
        assert (Hld:Z.lcm d (Z.abs e)=d).
        { pose proof (Hmax _ Hlcm).
          pose proof (Z.divide_pos_le d (Z.lcm d (Z.abs e)) (proj1 Hlcm) (Z.divide_lcm_l d (Z.abs e))). lia. }
        assert (Hed:(e|d)).
        { apply Z.divide_abs_l. rewrite <-Hld. apply Z.divide_lcm_r. }
        destruct Hed as [j Hj]. exists (j*q+k). cbn in Hq,Hk. nia.
  - exists CEmpty. split;[exact I|]. split.
    + intros z Hz. exfalso. apply Hempty. exists z;exact Hz.
    + intros c Hc z Hz;contradiction.
Qed.
Lemma interval_alpha_correct X : interval_alpha_spec X (interval_alpha X).
Proof. unfold interval_alpha. apply epsilon_spec,interval_alpha_exists. Qed.
Lemma congruence_alpha_correct X : congruence_alpha_spec X (congruence_alpha X).
Proof. unfold congruence_alpha. apply epsilon_spec,congruence_alpha_exists. Qed.
Lemma interval_galois X i : interval_le (interval_alpha X) i <-> subset X (imem i).
Proof.
  destruct (interval_alpha_correct X) as [_ [Hcover Hleast]]. split.
  - intros H z Hz. apply H,Hcover,Hz.
  - apply Hleast.
Qed.
Lemma congruence_galois X c : congruence_le (congruence_alpha X) c <-> subset X (cmem c).
Proof.
  destruct (congruence_alpha_correct X) as [_ [Hcover Hleast]]. split.
  - intros H z Hz. apply H,Hcover,Hz.
  - apply Hleast.
Qed.
Lemma residues_alpha_exact X z : rmem (residues_alpha X) z <->
  exists v, X v /\ v mod modulus=z mod modulus.
Proof.
  unfold residues_alpha,rmem. rewrite filter_In. split.
  - intros [Hrange H]. destruct (excluded_middle_informative _) as [Hex|Hno];[exact Hex|discriminate].
  - intro H. split.
    + apply residue_elements_spec. split;[apply Z.mod_pos_bound,modulus_positive|exact I].
    + destruct (excluded_middle_informative _) as [Hex|Hno];[reflexivity|contradiction].
Qed.
Lemma residues_galois X R : residues_le (residues_alpha X) R <-> subset X (rmem R).
Proof.
  split.
  - intros H z Hz. apply H,residues_alpha_exact. exists z;auto.
  - intros H z Hz. apply residues_alpha_exact in Hz. destruct Hz as [v [Hv He]].
    specialize (H v Hv). destruct R;[exact I|]. cbn in *. rewrite <-He. exact H.
Qed.
Lemma scalar_galois X s : scalar_le (scalar_alpha X) s <-> subset X (scalar_gamma s).
Proof.
  change (interval_le (interval_alpha X) (fi s) /\ congruence_le (congruence_alpha X) (fc s) <->
    forall z, X z -> imem (fi s) z /\ cmem (fc s) z).
  rewrite interval_galois,congruence_galois. split.
  - intros [Hi Hc] z Hz. split;[apply Hi,Hz|apply Hc,Hz].
  - intro H. split;intros z Hz;[exact (proj1 (H z Hz))|exact (proj2 (H z Hz))].
Qed.
Lemma scalar_covers X z : X z -> scalar_gamma (scalar_alpha X) z.
Proof.
  intro Hz. split;[apply (proj1 (proj2 (interval_alpha_correct X)))|apply (proj1 (proj2 (congruence_alpha_correct X)))];exact Hz.
Qed.
Lemma scalar_gamma_mono a b : scalar_le a b -> subset (scalar_gamma a) (scalar_gamma b).
Proof. intros [Hi Hc] z [Hz Hq]. split;[apply Hi,Hz|apply Hc,Hq]. Qed.
Lemma scalar_join_upper X s : X s -> scalar_le s (scalar_join X).
Proof.
  intro Hs. split;intros z Hz.
  - apply (proj1 (proj2 (interval_alpha_correct _))). exists s;auto.
  - apply (proj1 (proj2 (congruence_alpha_correct _))). exists s;auto.
Qed.
Lemma scalar_join_least X s : (forall t, X t -> scalar_le t s) -> scalar_le (scalar_join X) s.
Proof.
  intro H. split;[apply interval_galois|apply congruence_galois];intros z [t [Ht Hz]];
    apply (H t Ht);exact Hz.
Qed.
Lemma water_le_refl V a : water_le V a a.
Proof. split;[intros x Hx z Hz;exact Hz|intros t Ht;split;intros z Hz;exact Hz]. Qed.
Lemma water_le_trans V a b c : water_le V a b -> water_le V b c -> water_le V a c.
Proof.
  intros [Hr Hn] [Hs Ho]. split.
  - intros x Hx z Hz. apply (Hs x Hx),(Hr x Hx),Hz.
  - intros t Ht. destruct (Hn t Ht) as [Hi Hc],(Ho t Ht) as [Hj Hd].
    split;intros z Hz;[apply Hj,Hi,Hz|apply Hd,Hc,Hz].
Qed.
Lemma water_bottom_le V a : water_le V water_bottom a.
Proof. split;[intros x Hx z Hz;contradiction|intros t Ht;split;intros z Hz;contradiction]. Qed.
Lemma water_le_top V a : water_le V a water_top.
Proof.
  split;[intros x Hx z Hz;exact I|intros t Ht;split;intros z Hz].
  - split;exact I.
  - exists z;ring.
Qed.
Lemma water_gamma_mono M V a b : water_le V a b -> subset (water_gamma M V a) (water_gamma M V b).
Proof.
  intros [Hr Hn] m [Hmr Hmn]. split.
  - intros x Hx. apply (Hr x Hx),Hmr,Hx.
  - intros t Ht. destruct (Hn t Ht) as [Hi Hc],(Hmn t Ht) as [Hz Hq]. split;[apply Hi,Hz|apply Hc,Hq].
Qed.
Lemma water_join_upper V X a : X a -> water_le V a (water_join X).
Proof.
  intro Ha. split.
  - intros x Hx z Hz. apply residues_alpha_exact. exists z. split;[exists a;auto|reflexivity].
  - intros t Ht. apply scalar_join_upper. exists a;auto.
Qed.
Lemma water_join_least V X a : (forall b, X b -> water_le V b a) -> water_le V (water_join X) a.
Proof.
  intro H. split.
  - intros x Hx. apply residues_galois. intros z [b [Hb Hz]]. apply (proj1 (H b Hb) x Hx),Hz.
  - intros t Ht. apply scalar_join_least. intros s [b [Hb ->]]. apply (proj2 (H b Hb)),Ht.
Qed.
Theorem water_galois M V X a : water_le V (water_alpha M X) a <-> subset X (water_gamma M V a).
Proof.
  split.
  - intros [Hr Hn] m Hm. split.
    + intros x Hx. apply (proj1 (residues_galois _ _) (Hr x Hx)). exists m;auto.
    + intros t Ht. apply (proj1 (scalar_galois _ _) (Hn t Ht)). exists m;auto.
  - intro H. split.
    + intros x Hx. apply residues_galois. intros z [m [Hm ->]]. apply (proj1 (H m Hm)),Hx.
    + intros t Ht. apply scalar_galois. intros z [m [Hm ->]]. apply (proj2 (H m Hm)),Ht.
Qed.
Lemma water_covers M V X : subset X (water_gamma M V (water_alpha M X)).
Proof. apply water_galois,water_le_refl. Qed.
Lemma water_alpha_mono M V X Y : subset X Y -> water_le V (water_alpha M X) (water_alpha M Y).
Proof.
  intro H. apply water_galois. intros m Hm. apply (water_covers M V Y),H,Hm.
Qed.
Lemma water_join_mono V X Y :
  (forall a, X a -> exists b, Y b /\ water_le V a b) -> water_le V (water_join X) (water_join Y).
Proof.
  intro H. apply water_join_least. intros a Ha. destruct (H a Ha) as [b [Hb Hab]].
  eapply water_le_trans;[exact Hab|apply water_join_upper,Hb].
Qed.
Lemma water_join_sound M V X a : X a -> subset (water_gamma M V a) (water_gamma M V (water_join X)).
Proof. intro H. apply water_gamma_mono,water_join_upper,H. Qed.
