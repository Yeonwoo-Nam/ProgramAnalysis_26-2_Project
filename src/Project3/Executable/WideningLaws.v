From DAnalyzer.Project3.Executable Require Export DomainLaws.
From Stdlib Require Import NArith Nnat.
From Stdlib Require Import Wellfounded.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition interval_rank ts i : rank := (0%N,(0%N,(interval_phase i,interval_weight ts i))).
Definition congruence_rank c : rank := (0%N,(0%N,(congruence_phase c,congruence_weight c))).
Definition lower_weight ts l : N := match l with
| None => 0%N | Some z => (1+N.of_nat(length(List.filter (fun t => Z.ltb t z) ts)))%N end.
Definition upper_weight ts u : N := match u with
| None => 0%N | Some z => (1+N.of_nat(length(List.filter (fun t => Z.ltb z t) ts)))%N end.

Definition residue_valid modulus r := match r with
| RS.RAll => True | RS.RSet xs => forall x, In x xs -> 0<=x<modulus end.

Definition residue_rank modulus r : rank := (0%N,(0%N,(0%N,residue_weight modulus r))).

Definition numeric_valid a := residue_valid modulus_left (rleft(vr a)) /\
  residue_valid modulus_right (rright(vr a)).

Definition pair_valid d := interval_valid (fi(sum_info d)) /\ interval_valid (fi(diff_info d)).

Definition memory_valid vars a := bounded_cells vars (env a) /\
  (forall x c, SMap.find x (env a)=Some c -> numeric_valid (numbers c)) /\
  (forall x y d, RMap.find (x,y) (relational a)=Some d -> In x vars /\ In y vars /\ pair_valid d).

Definition state_valid vars a := match a with None => True | Some a => memory_valid vars a end.

Definition location_rank vars ls : rank := (0%N,(0%N,(0%N,
  N.of_nat(length(List.filter (fun x => negb(string_mem x ls)) vars))))).

Definition undef_rank (b : bool) : rank := (0%N,(0%N,(0%N,if b then 0%N else 1%N))).

(* Lemmas and theorems. *)

Lemma filter_length_le {A} (p q : A -> bool) xs :
  (forall x, In x xs -> p x=true -> q x=true) ->
  (length(List.filter p xs)<=length(List.filter q xs))%nat.
Proof.
  induction xs as [|x xs IH];cbn [List.filter length];intro H;[lia|].
  assert (Ht:(length(List.filter p xs)<=length(List.filter q xs))%nat)
    by (apply IH;intros y Hy;apply H;right;assumption).
  specialize (H x (or_introl eq_refl)). destruct (p x),(q x);cbn [length] in *;intuition lia.
Qed.

Lemma filter_length_lt {A} (p q : A -> bool) xs :
  (forall x, In x xs -> p x=true -> q x=true) ->
  (exists x, In x xs /\ p x=false /\ q x=true) ->
  (length(List.filter p xs)<length(List.filter q xs))%nat.
Proof.
  induction xs as [|x xs IH];cbn [List.filter length];intros H [y [Hy [Hp Hq]]];[contradiction|].
  assert (Htail:forall z, In z xs -> p z=true -> q z=true)
    by (intros z Hz;apply H;right;assumption).
  destruct Hy as [<-|Hy].
  - rewrite Hp,Hq. cbn [length]. pose proof (filter_length_le p q xs Htail);lia.
  - pose proof (IH Htail (ex_intro _ y (conj Hy (conj Hp Hq)))) as Hlt.
    specialize (H x (or_introl eq_refl)). destruct (p x),(q x);cbn [length] in *;intuition lia.
Qed.

Lemma lower_threshold_member ts z t : lower_threshold ts z=Some t -> In t ts.
Proof.
  revert t. induction ts as [|x xs IH];intro t;cbn [lower_threshold];[discriminate|].
  destruct (Z.leb x z);destruct (lower_threshold xs z) as [r|] eqn:Hr;intro H;
    inversion H;subst;try (left;reflexivity);try (right;apply IH;reflexivity).
  destruct (Z.max_dec x r) as [He|He];rewrite He;[left;reflexivity|right;apply IH;reflexivity].
Qed.

Lemma upper_threshold_member ts z t : upper_threshold ts z=Some t -> In t ts.
Proof.
  revert t. induction ts as [|x xs IH];intro t;cbn [upper_threshold];[discriminate|].
  destruct (Z.leb z x);destruct (upper_threshold xs z) as [r|] eqn:Hr;intro H;
    inversion H;subst;try (left;reflexivity);try (right;apply IH;reflexivity).
  destruct (Z.min_dec x r) as [He|He];rewrite He;[left;reflexivity|right;apply IH;reflexivity].
Qed.

Lemma lower_threshold_progress ts old fresh : lower_le old fresh=false ->
  (lower_weight ts (match fresh with None => None | Some z => lower_threshold ts z end)<
   lower_weight ts old)%N.
Proof.
  destruct old as [old|],fresh as [fresh|];cbn [lower_le];try discriminate.
  - intro H. apply Z.leb_gt in H. destruct (lower_threshold ts fresh) as [t|] eqn:Ht.
    + pose proof (lower_threshold_sound ts fresh) as Hbound;rewrite Ht in Hbound.
      pose proof (@lower_threshold_member ts fresh t Ht) as Hin.
      assert (Hlt:(length(List.filter (fun x => Z.ltb x t) ts)<
                   length(List.filter (fun x => Z.ltb x old) ts))%nat).
      { apply filter_length_lt.
        - intros x Hx Hsmall. apply Z.ltb_lt in Hsmall;apply Z.ltb_lt;lia.
        - exists t;repeat split;try assumption;[apply Z.ltb_irrefl|apply Z.ltb_lt;lia]. }
      cbn [lower_weight]. lia.
    + cbn [lower_weight];lia.
  - intro H;cbn [lower_weight];lia.
Qed.

Lemma upper_threshold_progress ts old fresh : upper_le fresh old=false ->
  (upper_weight ts (match fresh with None => None | Some z => upper_threshold ts z end)<
   upper_weight ts old)%N.
Proof.
  destruct old as [old|],fresh as [fresh|];cbn [upper_le];try discriminate.
  - intro H. apply Z.leb_gt in H. destruct (upper_threshold ts fresh) as [t|] eqn:Ht.
    + pose proof (upper_threshold_sound ts fresh) as Hbound;rewrite Ht in Hbound.
      pose proof (@upper_threshold_member ts fresh t Ht) as Hin.
      assert (Hlt:(length(List.filter (fun x => Z.ltb t x) ts)<
                   length(List.filter (fun x => Z.ltb old x) ts))%nat).
      { apply filter_length_lt.
        - intros x Hx Hlarge. apply Z.ltb_lt in Hlarge;apply Z.ltb_lt;lia.
        - exists t;repeat split;try assumption;[apply Z.ltb_irrefl|apply Z.ltb_lt;lia]. }
      cbn [upper_weight]. lia.
    + cbn [upper_weight];lia.
  - intro H;cbn [upper_weight];lia.
Qed.

Lemma strict_rank_progress a b (P : Prop) : rank_lt a b -> rank_le a b /\ (a=b -> P).
Proof.
  intro H;split;[left;exact H|intro Heq;subst;exfalso;exact (@rank_lt_irrefl b H)].
Qed.

Lemma interval_weight_bounds ts l u : interval_weight ts (IRange l u)=
  (lower_weight ts l+upper_weight ts u)%N.
Proof. reflexivity. Qed.

Lemma interval_bounds_decrease ts l u p q :
  (lower_weight ts p<=lower_weight ts l)%N -> (upper_weight ts q<=upper_weight ts u)%N ->
  ((lower_weight ts p<lower_weight ts l)%N \/ (upper_weight ts q<upper_weight ts u)%N) ->
  rank_lt (interval_rank ts (IRange p q)) (interval_rank ts (IRange l u)).
Proof.
  intros Hl Hu Hstrict. apply rank_lt_spec. cbn [interval_rank interval_phase fst snd].
  rewrite !interval_weight_bounds. intuition lia.
Qed.

Lemma threshold_interval_progress ts old fresh :
  rank_le (interval_rank ts (threshold_interval ts old fresh)) (interval_rank ts old) /\
  (interval_rank ts (threshold_interval ts old fresh)=interval_rank ts old -> ileb fresh old=true).
Proof.
  destruct old as [|l u],fresh as [|p q];cbn [threshold_interval].
  - split;[right;reflexivity|reflexivity].
  - apply strict_rank_progress. apply rank_lt_spec;cbn [interval_rank interval_phase fst snd];intuition lia.
  - split;[right;reflexivity|reflexivity].
  - destruct (lower_le l p) eqn:Hl, (upper_le q u) eqn:Hu.
    + split;[right;reflexivity|intros _;cbn [ileb];rewrite Hl,Hu;reflexivity].
    + apply strict_rank_progress. pose proof (@upper_threshold_progress ts u q Hu) as Hr.
      apply interval_bounds_decrease;try lia;auto.
    + apply strict_rank_progress. pose proof (@lower_threshold_progress ts l p Hl) as Hr.
      apply interval_bounds_decrease;try lia;auto.
    + apply strict_rank_progress. pose proof (@lower_threshold_progress ts l p Hl) as Hlower.
      pose proof (@upper_threshold_progress ts u q Hu) as Hupper.
      apply interval_bounds_decrease;try lia;auto.
Qed.

Lemma cnorm_rank d r : congruence_rank (cnorm d r)=congruence_rank (Cong d r).
Proof.
  unfold congruence_rank,cnorm;cbn [congruence_phase congruence_weight].
  rewrite Z.abs_involutive.
  destruct (Z.eq_dec d 0) as [->|Hd];[reflexivity|].
  assert (Habs:Z.eqb (Z.abs d) 0=false) by (apply Z.eqb_neq;intro H;apply Hd,Z.abs_0_iff,H).
  rewrite Habs,(proj2 (Z.eqb_neq d 0) Hd);reflexivity.
Qed.

Lemma congruence_same_step_upper d r e s :
  Z.gcd d (Z.gcd e (r-s))=Z.abs d -> cleb (Cong e s) (Cong d r)=true.
Proof.
  intro Hg. apply cleb_complete. intros z Hz.
  assert (Hjoin:cmem (cjoin (Cong d r) (Cong e s)) z) by (apply cjoin_sound;right;assumption).
  cbn [cjoin] in Hjoin. rewrite cnorm_spec,Hg in Hjoin.
  rewrite cmem_divide in Hjoin |- *. apply Z.divide_abs_l,Hjoin.
Qed.

Lemma congruence_step_decrease d r g s : d<>0 -> 0<g -> g<Z.abs d ->
  rank_lt (congruence_rank (Cong g s)) (congruence_rank (Cong d r)).
Proof.
  intros Hd Hg Hlt. unfold congruence_rank,congruence_phase,congruence_weight.
  rewrite (proj2 (Z.eqb_neq g 0) ltac:(lia)),(proj2 (Z.eqb_neq d 0) Hd),Z.abs_eq by lia.
  assert (Hscore:(Z.to_N(g-1)<Z.to_N(Z.abs d-1))%N)
    by (apply Z2N.inj_lt;lia).
  apply rank_lt_spec;cbn [fst snd];intuition lia.
Qed.

Lemma cjoin_progress old fresh :
  rank_le (congruence_rank (cjoin old fresh)) (congruence_rank old) /\
  (congruence_rank (cjoin old fresh)=congruence_rank old -> cleb fresh old=true).
Proof.
  destruct old as [|d r],fresh as [|e s];cbn [cjoin cnormalize];try rewrite cnorm_rank.
  - split;[right;reflexivity|reflexivity].
  - apply strict_rank_progress. unfold congruence_rank,congruence_phase.
    destruct (Z.eqb e 0);apply rank_lt_spec;cbn [fst snd];intuition lia.
  - split;[right;reflexivity|reflexivity].
  - remember (Z.gcd d (Z.gcd e (r-s))) as g eqn:Heq.
    destruct (Z.eq_dec g 0) as [Hg|Hg].
    + assert (Hd:d=0) by (apply Z.gcd_eq_0_l with (m:=Z.gcd e (r-s));lia).
      assert (Hinner:Z.gcd e (r-s)=0) by (apply Z.gcd_eq_0_r with (n:=d);lia).
      apply Z.gcd_eq_0 in Hinner;destruct Hinner as [He Hrs].
      assert (Hr:r=s) by lia. subst d e s g. rewrite Hg.
      split;[right;reflexivity|intros _;apply cleb_refl].
    + assert (Hpos:0<g) by (pose proof (Z.gcd_nonneg d (Z.gcd e (r-s)));lia).
      destruct (Z.eq_dec d 0) as [Hd|Hd].
      * subst d. apply strict_rank_progress. unfold congruence_rank,congruence_phase.
        rewrite (proj2 (Z.eqb_neq g 0) Hg),Z.eqb_refl. apply rank_lt_spec;cbn [fst snd];intuition lia.
      * assert (Hbound:g<=Z.abs d).
        { apply Z.divide_pos_le;[pose proof (Z.abs_nonneg d);pose proof (Z.abs_0_iff d);lia|].
          rewrite Z.divide_abs_r. rewrite Heq. apply Z.gcd_divide_l. }
        destruct (proj1 (Z.lt_eq_cases g (Z.abs d)) Hbound) as [Hlt|Hequal].
        -- apply strict_rank_progress. apply congruence_step_decrease;assumption.
        -- split.
           ++ right. unfold congruence_rank,congruence_phase,congruence_weight.
              rewrite (proj2 (Z.eqb_neq g 0) Hg),(proj2 (Z.eqb_neq d 0) Hd),Hequal,Z.abs_involutive.
              reflexivity.
           ++ intros _. apply congruence_same_step_upper. lia.
Qed.

Lemma rank_add_equal a b c d : rank_le a b -> rank_le c d ->
  rank_add a c=rank_add b d -> a=b /\ c=d.
Proof.
  intros [H|H] G Heq.
  - exfalso. pose proof (rank_add_lt H G) as Hlt. rewrite Heq in Hlt;exact (rank_lt_irrefl Hlt).
  - subst a. split;[reflexivity|]. destruct G as [G|G];[|exact G].
    exfalso. assert (Hlt:rank_lt (rank_add b c) (rank_add b d))
      by (apply rank_add_lt_r;[right;reflexivity|exact G]).
    rewrite Heq in Hlt;exact (rank_lt_irrefl Hlt).
Qed.

Lemma progress_add a b c d (P Q : Prop) :
  rank_le a b /\ (a=b -> P) -> rank_le c d /\ (c=d -> Q) ->
  rank_le (rank_add a c) (rank_add b d) /\ (rank_add a c=rank_add b d -> P /\ Q).
Proof.
  intros [H HP] [G GQ]. split;[apply rank_add_le;assumption|].
  intro Heq. destruct (rank_add_equal H G Heq) as [Hab Hcd];split;auto.
Qed.

Lemma scalar_rank_split ts a : scalar_rank ts a=
  rank_add (interval_rank ts (fi a)) (congruence_rank (fc a)).
Proof. reflexivity. Qed.

Lemma scalar_widen_projection ts a b : scalar_widen_with ts a b=
  {|fi:=threshold_interval ts (fi a) (ijoin (fi a) (fi b));fc:=cjoin (fc a) (fc b)|}.
Proof. reflexivity. Qed.

Lemma scalar_widen_progress ts old fresh : interval_valid (fi fresh) ->
  rank_le (scalar_rank ts (scalar_widen_with ts old fresh)) (scalar_rank ts old) /\
  (scalar_rank ts (scalar_widen_with ts old fresh)=scalar_rank ts old -> sleb fresh old=true).
Proof.
  intro Hvalid. rewrite scalar_widen_projection,!scalar_rank_split. cbn [fi fc].
  pose proof (threshold_interval_progress ts (fi old) (ijoin (fi old) (fi fresh))) as Hi.
  pose proof (cjoin_progress (fc old) (fc fresh)) as Hc.
  destruct (progress_add Hi Hc) as [Hrank Hequal]. split;[exact Hrank|].
  intro Heq. destruct (Hequal Heq) as [Hinterval Hcong].
  unfold sleb;apply Bool.andb_true_iff;split;[|exact Hcong].
  eapply ileb_trans;[|exact Hinterval]. apply ileb_complete_valid;[exact Hvalid|].
  intros z Hz;apply ijoin_sound;right;exact Hz.
Qed.

Lemma residue_cardinality_bound modulus xs : 0<modulus ->
  (forall x, In x xs -> 0<=x<modulus) ->
  (length(nodup Z.eq_dec xs)<=Z.to_nat modulus)%nat.
Proof.
  intros Hmod Hvalid.
  pose (universe:=map Z.of_nat (seq 0 (Z.to_nat modulus))).
  assert (Hincl:incl (nodup Z.eq_dec xs) universe).
  { intros x Hx. apply nodup_In in Hx. specialize (Hvalid x Hx).
    unfold universe. apply in_map_iff. exists (Z.to_nat x);split.
    - apply Z2Nat.id;lia.
    - apply in_seq. pose proof (Z2Nat.id modulus ltac:(lia)).
      pose proof (Z2Nat.id x ltac:(lia)). lia. }
  pose proof (NoDup_incl_length (NoDup_nodup Z.eq_dec xs) Hincl) as Hlen.
  unfold universe in Hlen;rewrite length_map,length_seq in Hlen;exact Hlen.
Qed.

Lemma residue_join_progress modulus old fresh : 0<modulus ->
  residue_valid modulus old -> residue_valid modulus fresh ->
  rank_le (residue_rank modulus (canonical_set (RS.rjoin old fresh))) (residue_rank modulus old) /\
  (residue_rank modulus (canonical_set (RS.rjoin old fresh))=residue_rank modulus old ->
    RS.rleb fresh old=true).
Proof.
  intros Hmod Hold Hfresh. destruct old as [|xs],fresh as [|ys];cbn [RS.rjoin canonical_set].
  - split;[right;reflexivity|reflexivity].
  - split;[right;reflexivity|intros _;reflexivity].
  - apply strict_rank_progress. apply rank_lt_spec;cbn [residue_rank residue_weight fst snd];intuition lia.
  - unfold residue_valid in Hold,Hfresh.
    assert (Hvalid:forall x, In x (xs++ys) -> 0<=x<modulus).
    { intros x Hx;apply in_app_iff in Hx;destruct Hx;auto. }
    pose proof (@residue_cardinality_bound modulus (xs++ys) Hmod Hvalid) as Hbound.
    assert (Hincl:incl (nodup Z.eq_dec xs) (nodup Z.eq_dec (xs++ys))).
    { intros x Hx;apply nodup_In in Hx;apply nodup_In;apply in_app_iff;left;exact Hx. }
    pose proof (NoDup_incl_length (NoDup_nodup Z.eq_dec xs) Hincl) as Hlength.
    unfold residue_rank,residue_weight. rewrite nodup_fixed_point by apply NoDup_nodup.
    assert (HboundN:(N.of_nat(length(nodup Z.eq_dec (xs++ys)))<=Z.to_N modulus)%N).
    { rewrite <-Z_nat_N;lia. }
    split.
    + assert (Hle :
        (1 + (Z.to_N modulus - N.of_nat (length (nodup Z.eq_dec (xs ++ ys)))) <=
         1 + (Z.to_N modulus - N.of_nat (length (nodup Z.eq_dec xs))))%N) by lia.
      apply N.lt_eq_cases in Hle. destruct Hle as [Hlt|Heq].
      * left;apply rank_lt_spec;cbn [fst snd];intuition lia.
      * right;now rewrite Heq.
    + intro Heq. pose proof (f_equal (fun r : rank => snd(snd(snd r))) Heq) as Hweight.
      cbn [snd] in Hweight.
      assert (Hlen:(length(nodup Z.eq_dec (xs++ys))<=length(nodup Z.eq_dec xs))%nat) by lia.
      pose proof (NoDup_length_incl (NoDup_nodup Z.eq_dec xs) Hlen Hincl) as Hreverse.
      apply rs_leb_spec. intros y Hy.
      assert (Hin:In y (nodup Z.eq_dec (xs++ys))) by (apply nodup_In;apply in_app_iff;right;exact Hy).
      specialize (Hreverse y Hin);now apply nodup_In in Hreverse.
Qed.

Lemma residue_cap_progress limit modulus old fresh : 0<modulus ->
  residue_valid modulus old -> residue_valid modulus fresh ->
  rank_le (residue_rank modulus (cap_residue_set limit (canonical_set (RS.rjoin old fresh)))) (residue_rank modulus old) /\
  (residue_rank modulus (cap_residue_set limit (canonical_set (RS.rjoin old fresh)))=residue_rank modulus old ->
    RS.rleb fresh old=true).
Proof.
  intros Hmod Hold Hfresh.
  pose proof (@residue_join_progress modulus old fresh Hmod Hold Hfresh) as Hjoin.
  destruct (canonical_set (RS.rjoin old fresh)) as [|xs] eqn:Hjoined;[exact Hjoin|].
  cbn [cap_residue_set];destruct (Nat.leb (length xs) limit);[exact Hjoin|].
  destruct old as [|ys];[split;[right;reflexivity|intros _;destruct fresh;reflexivity]|].
  apply strict_rank_progress;apply rank_lt_spec;cbn [residue_rank residue_weight fst snd];intuition lia.
Qed.

Lemma residue_widen_progress limit modulus old fresh : 0<modulus ->
  residue_valid modulus old -> residue_valid modulus fresh ->
  rank_le (residue_rank modulus (widen_residue_set limit old fresh)) (residue_rank modulus old) /\
  (residue_rank modulus (widen_residue_set limit old fresh)=residue_rank modulus old ->
    RS.rleb fresh old=true).
Proof.
  intros Hmod Hold Hfresh;unfold widen_residue_set.
  pose proof(@residue_join_progress modulus old fresh Hmod Hold Hfresh) as Hj.
  destruct(RS.rleb fresh old) eqn:Hstable.
  - split;[exact(proj1 Hj)|intros _;reflexivity].
  - destruct limit as [n|];[|exact Hj].
    pose proof(@residue_cap_progress n modulus old fresh Hmod Hold Hfresh) as Hc.
    now rewrite Hstable in Hc.
Qed.

Lemma scalar_widen_nonincrease ts old fresh :
  rank_le (scalar_rank ts (scalar_widen_with ts old fresh)) (scalar_rank ts old).
Proof.
  rewrite scalar_widen_projection,!scalar_rank_split;cbn [fi fc]. apply rank_add_le.
  - apply (proj1 (threshold_interval_progress ts (fi old) (ijoin (fi old) (fi fresh)))).
  - apply (proj1 (cjoin_progress (fc old) (fc fresh))).
Qed.

Lemma imem_interval_valid i z : imem i z -> interval_valid i.
Proof. destruct i as [|[l|] [u|]];cbn [imem interval_valid];intuition lia. Qed.

Lemma numeric_nonempty_interval a : Scalar.emptyb a=false -> interval_valid (fi(vs a)).
Proof.
  unfold Scalar.emptyb,scalar_emptyb. pose proof (scalar_case_correct (vs a)) as Hcase.
  unfold scalar_case_spec in Hcase. destruct (scalar_case (vs a)) as [|k|];intro H;[discriminate| |].
  - apply (@imem_interval_valid (fi(vs a)) k). apply (proj1 (proj2 (Hcase k) eq_refl)).
  - destruct Hcase as [x [y [Hx _]]]. apply (@imem_interval_valid (fi(vs a)) x),Hx.
Qed.

Lemma numeric_widen_projection limit ts old fresh : vs(Scalar.widen_with limit ts old fresh)=
  scalar_widen_with ts (vs old) (vs fresh).
Proof. reflexivity. Qed.

Lemma numeric_rank_split ts a : numeric_rank ts a=rank_add (scalar_rank ts (vs a))
  (rank_add (residue_rank modulus_left (rleft(vr a))) (residue_rank modulus_right (rright(vr a)))).
Proof. reflexivity. Qed.

Lemma numeric_widen_left limit ts old fresh : rleft(vr(Scalar.widen_with limit ts old fresh))=
  widen_residue_set limit (rleft(vr old)) (rleft(vr fresh)).
Proof. reflexivity. Qed.

Lemma numeric_widen_right limit ts old fresh : rright(vr(Scalar.widen_with limit ts old fresh))=
  widen_residue_set limit (rright(vr old)) (rright(vr fresh)).
Proof. reflexivity. Qed.

Lemma numeric_widen_progress limit ts old fresh : numeric_valid old -> numeric_valid fresh ->
  rank_le (numeric_rank ts (Scalar.widen_with limit ts old fresh)) (numeric_rank ts old) /\
  (numeric_rank ts (Scalar.widen_with limit ts old fresh)=numeric_rank ts old -> Scalar.leb fresh old=true).
Proof.
  intros [Hol Hor] [Hfl Hfr]. rewrite !numeric_rank_split,numeric_widen_projection.
  rewrite numeric_widen_left,numeric_widen_right.
  pose proof (@residue_widen_progress limit modulus_left (rleft(vr old)) (rleft(vr fresh))
    modulus_left_positive Hol Hfl) as Hl.
  pose proof (@residue_widen_progress limit modulus_right (rright(vr old)) (rright(vr fresh))
    modulus_right_positive Hor Hfr) as Hr.
  assert (Hs:rank_le (scalar_rank ts (scalar_widen_with ts (vs old) (vs fresh))) (scalar_rank ts (vs old)) /\
    (scalar_rank ts (scalar_widen_with ts (vs old) (vs fresh))=scalar_rank ts (vs old) ->
      Scalar.emptyb fresh=false -> sleb (vs fresh) (vs old)=true)).
  { split;[apply scalar_widen_nonincrease|]. intros Heq Hnonempty.
    apply (proj2 (@scalar_widen_progress ts (vs old) (vs fresh) (numeric_nonempty_interval fresh Hnonempty))),Heq. }
  destruct (progress_add Hs (progress_add Hl Hr)) as [Hrank Hequal]. split;[exact Hrank|].
  intro Heq. destruct (Hequal Heq) as [Hscalar [Hleft Hright]].
  unfold Scalar.leb,rleb. destruct (Scalar.emptyb fresh) eqn:Hempty;[reflexivity|].
  rewrite Hleft,Hright,(Hscalar eq_refl);reflexivity.
Qed.

Lemma last_rank_le n m : (n<=m)%N -> rank_le (0%N,(0%N,(0%N,n))) (0%N,(0%N,(0%N,m))).
Proof.
  intro H. apply N.lt_eq_cases in H. destruct H as [H| ->];[left;apply rank_lt_spec;cbn;intuition lia|right;reflexivity].
Qed.

Lemma undef_progress old fresh :
  rank_le (undef_rank (old||fresh)) (undef_rank old) /\
  (undef_rank (old||fresh)=undef_rank old -> implb fresh old=true).
Proof.
  destruct old,fresh;try (split;[right;reflexivity|reflexivity]).
  apply strict_rank_progress;apply rank_lt_spec;cbn [undef_rank fst snd orb];intuition lia.
Qed.

Lemma forallb_false_witness {A} (p : A -> bool) xs : forallb p xs=false ->
  exists x, In x xs /\ p x=false.
Proof.
  induction xs as [|x xs IH];cbn [forallb];[discriminate|].
  destruct (p x) eqn:Hx;cbn [andb].
  - intro H. destruct (IH H) as [y [Hy Hp]]. exists y;split;[right;exact Hy|exact Hp].
  - intros _. exists x;split;[left;reflexivity|exact Hx].
Qed.

Lemma location_progress vars old fresh : incl fresh vars ->
  rank_le (location_rank vars (union_locations old fresh)) (location_rank vars old) /\
  (location_rank vars (union_locations old fresh)=location_rank vars old ->
    forallb (fun x => string_mem x old) fresh=true).
Proof.
  intro Hscope.
  assert (Hsub:forall x, In x vars -> negb(string_mem x (union_locations old fresh))=true ->
    negb(string_mem x old)=true).
  { intros x Hx Hmissing. apply Bool.negb_true_iff in Hmissing. apply Bool.negb_true_iff.
    unfold string_mem in *. destruct (in_dec string_dec x (union_locations old fresh));[discriminate|].
    destruct (in_dec string_dec x old);[|reflexivity]. exfalso;apply n.
    unfold union_locations;apply nodup_In,in_app_iff;left;assumption. }
  pose proof (filter_length_le _ _ vars Hsub) as Hle.
  split;[apply last_rank_le;lia|]. intro Heq.
  pose proof (f_equal (fun r : rank => snd(snd(snd r))) Heq) as Hlen;cbn [location_rank snd] in Hlen.
  destruct (forallb (fun x => string_mem x old) fresh) eqn:Hin;[reflexivity|].
  apply forallb_false_witness in Hin;destruct Hin as [x [Hx Hmissing]].
  assert (Hstrict:(length(List.filter (fun x => negb(string_mem x (union_locations old fresh))) vars)<
    length(List.filter (fun x => negb(string_mem x old)) vars))%nat).
  { apply filter_length_lt;[exact Hsub|]. exists x;repeat split.
    - apply Hscope,Hx.
    - apply Bool.negb_false_iff,string_mem_spec. unfold union_locations;apply nodup_In,in_app_iff;right;exact Hx.
    - apply Bool.negb_true_iff,Hmissing. }
  lia.
Qed.

Lemma cell_rank_split ts vars c : cell_rank ts vars c=rank_add (numeric_rank ts (numbers c))
  (rank_add (undef_rank (may_undef c)) (location_rank vars (locations c))).
Proof. reflexivity. Qed.

Lemma cell_widen_progress limit ts vars old fresh : numeric_valid (numbers old) ->
  numeric_valid (numbers fresh) -> incl (locations fresh) vars ->
  rank_le (cell_rank ts vars (cell_widen_with limit ts old fresh)) (cell_rank ts vars old) /\
  (cell_rank ts vars (cell_widen_with limit ts old fresh)=cell_rank ts vars old -> cell_leb fresh old=true).
Proof.
  intros Hold Hfresh Hloc. rewrite !cell_rank_split.
  cbn [cell_widen_with numbers may_undef locations].
  destruct (progress_add (@numeric_widen_progress limit ts (numbers old) (numbers fresh) Hold Hfresh)
    (progress_add (undef_progress (may_undef old) (may_undef fresh))
      (@location_progress vars (locations old) (locations fresh) Hloc))) as [Hrank Hequal].
  split;[exact Hrank|]. intro Heq. destruct (Hequal Heq) as [Hn [Hu Hp]].
  unfold cell_leb;rewrite Hn,Hu,Hp;reflexivity.
Qed.

Lemma pair_widen_progress ts old fresh : pair_valid fresh ->
  rank_le (pair_rank ts (pair_widen_with ts old fresh)) (pair_rank ts old) /\
  (pair_rank ts (pair_widen_with ts old fresh)=pair_rank ts old -> pair_leb fresh old=true).
Proof.
  intros [Hs Hd]. unfold pair_rank,pair_widen_with;cbn [sum_info diff_info].
  destruct (progress_add (@scalar_widen_progress ts (sum_info old) (sum_info fresh) Hs)
    (@scalar_widen_progress ts (diff_info old) (diff_info fresh) Hd)) as [Hrank Hequal].
  split;[exact Hrank|]. intro Heq. destruct (Hequal Heq) as [Hsum Hdiff].
  unfold pair_leb;rewrite Hsum,Hdiff;reflexivity.
Qed.

Lemma cjoin_top_l c : cjoin ctop c=ctop.
Proof. destruct c;unfold cjoin,ctop;try reflexivity;rewrite Z.gcd_1_l;reflexivity. Qed.

Lemma cjoin_top_r c : cjoin c ctop=ctop.
Proof.
  destruct c;unfold cjoin,ctop;try reflexivity.
  rewrite Z.gcd_1_l,Z.gcd_1_r. unfold cnorm;cbn [Z.abs];rewrite Z.mod_1_r;reflexivity.
Qed.

Lemma ijoin_top_l i : ijoin itop i=itop.
Proof. unfold ijoin,itop;destruct (inormalize i) as [|[l|] [u|]];reflexivity. Qed.

Lemma ijoin_top_r i : ijoin i itop=itop.
Proof. unfold ijoin,itop;destruct (inormalize i) as [|[l|] [u|]];reflexivity. Qed.

Lemma threshold_interval_top_l ts i : threshold_interval ts itop i=itop.
Proof. destruct i as [|[l|] [u|]];reflexivity. Qed.

Lemma threshold_interval_top_r ts i : threshold_interval ts i itop=itop.
Proof. destruct i as [|[l|] [u|]];reflexivity. Qed.

Lemma scalar_widen_top_l ts a : scalar_widen_with ts stop a=stop.
Proof.
  rewrite scalar_widen_projection;cbn [stop fi fc];rewrite ijoin_top_l,cjoin_top_l,threshold_interval_top_l;reflexivity.
Qed.

Lemma scalar_widen_top_r ts a : scalar_widen_with ts a stop=stop.
Proof.
  rewrite scalar_widen_projection;cbn [stop fi fc];rewrite ijoin_top_r,cjoin_top_r,threshold_interval_top_r;reflexivity.
Qed.

Lemma pair_widen_top_l ts a : pair_widen_with ts pair_top a=pair_top.
Proof. unfold pair_widen_with,pair_top;cbn [sum_info diff_info];rewrite !scalar_widen_top_l;reflexivity. Qed.

Lemma pair_widen_top_r ts a : pair_widen_with ts a pair_top=pair_top.
Proof. unfold pair_widen_with,pair_top;cbn [sum_info diff_info];rewrite !scalar_widen_top_r;reflexivity. Qed.

Lemma get_widen_cell limit ts a b x : get (cells_widen_with limit ts a b) x=
  cell_widen_with limit ts (get a x) (get b x).
Proof.
  unfold get,cells_widen_with;rewrite SF.map2_1bis by reflexivity.
  destruct (SMap.find x a),(SMap.find x b);reflexivity.
Qed.

Lemma get_widen_pair ts a b x y : get_pair (pairs_widen_with ts a b) x y=
  pair_widen_with ts (get_pair a x y) (get_pair b x y).
Proof.
  unfold get_pair,pairs_widen_with;rewrite RF.map2_1bis by reflexivity.
  destruct (RMap.find (x,y) a),(RMap.find (x,y) b);cbn [join_pair_options];
    rewrite ?pair_widen_top_l,?pair_widen_top_r;reflexivity.
Qed.

Lemma bottom_numeric_valid : numeric_valid bottom.
Proof. split;intros x H;contradiction. Qed.

Lemma memory_get_numeric_valid vars a x : memory_valid vars a -> numeric_valid (numbers(get (env a) x)).
Proof.
  intros [_ [H _]]. unfold get;destruct (SMap.find x (env a)) eqn:Hx;
    [eapply H;exact Hx|apply bottom_numeric_valid].
Qed.

Lemma memory_get_pair_valid vars a x y : memory_valid vars a -> pair_valid (get_pair (relational a) x y).
Proof.
  intros [_ [_ H]]. unfold get_pair;destruct (RMap.find (x,y) (relational a)) eqn:Hd;
    [exact (proj2(proj2(H x y p Hd)))|split;exact I].
Qed.

Lemma progress_sum {A} xs (f g : A -> rank) (P : A -> Prop) :
  (forall x, In x xs -> rank_le (g x) (f x) /\ (g x=f x -> P x)) ->
  rank_le (rank_sum g xs) (rank_sum f xs) /\
  (rank_sum g xs=rank_sum f xs -> forall x, In x xs -> P x).
Proof.
  induction xs as [|x xs IH];intro H;[split;[right;reflexivity|intros _ y Hy;contradiction]|].
  assert (Hhead:=H x (or_introl eq_refl)).
  assert (Htail:forall y, In y xs -> rank_le (g y) (f y) /\ (g y=f y -> P y))
    by (intros y Hy;apply H;right;exact Hy).
  change (rank_le (rank_add (g x) (rank_sum g xs)) (rank_add (f x) (rank_sum f xs)) /\
    (rank_add (g x) (rank_sum g xs)=rank_add (f x) (rank_sum f xs) -> forall y, In y (x::xs) -> P y)).
  destruct (progress_add Hhead (IH Htail)) as [Hrank Hequal]. split;[exact Hrank|].
  intros Heq y Hy. destruct (Hequal Heq) as [Hhere Hthere];destruct Hy as [<-|Hy];auto.
Qed.

Lemma rank_sum_ext {A} xs (f g : A -> rank) :
  (forall x, In x xs -> f x=g x) -> rank_sum f xs=rank_sum g xs.
Proof.
  induction xs as [|x xs IH];intro H;[reflexivity|].
  change (rank_add (f x) (rank_sum f xs)=rank_add (g x) (rank_sum g xs)).
  rewrite (H x (or_introl eq_refl)),IH;[reflexivity|intros;apply H;right;assumption].
Qed.

Lemma cells_leb_on_scope vars a b : bounded_cells vars a -> bounded_cells vars b ->
  (forall x, In x vars -> cell_leb (get a x) (get b x)=true) -> cells_leb a b=true.
Proof.
  intros [Hka Hla] [Hkb Hlb] H. apply cells_leb_spec. intro x.
  destruct (in_dec string_dec x vars);[apply H;assumption|]. unfold get.
  destruct (SMap.find x a) eqn:Ha;[exfalso;apply n;eapply Hka;exact Ha|].
  destruct (SMap.find x b) eqn:Hb;[exfalso;apply n;eapply Hkb;exact Hb|apply cell_leb_refl].
Qed.

Lemma pairs_leb_on_scope vars a b :
  (forall x y d, RMap.find (x,y) b=Some d -> In x vars /\ In y vars) ->
  (forall x y, In x vars -> In y vars -> pair_leb (get_pair a x y) (get_pair b x y)=true) ->
  pairs_leb a b=true.
Proof.
  intros Hscope H. apply pairs_leb_spec. intros x y.
  destruct (RMap.find (x,y) b) eqn:Hb.
  - destruct (Hscope x y p Hb). apply H;assumption.
  - unfold get_pair at 2;rewrite Hb;apply pair_leb_top.
Qed.

Lemma memory_widen_rank limit ts vars old fresh : memory_rank ts vars (Memory.widen_with limit ts (Some old) (Some fresh))=
  rank_add
    (rank_sum (fun x => cell_rank ts vars (cell_widen_with limit ts (get (env old) x) (get (env fresh) x))) vars)
    (rank_sum (fun x => rank_sum (fun y => pair_rank ts
      (pair_widen_with ts (get_pair (relational old) x y) (get_pair (relational fresh) x y))) vars) vars).
Proof.
  unfold Memory.widen_with,memory_rank;cbn [env relational]. f_equal.
  - apply rank_sum_ext;intros x Hx;rewrite get_widen_cell;reflexivity.
  - apply rank_sum_ext;intros x Hx;apply rank_sum_ext;intros y Hy;rewrite get_widen_pair;reflexivity.
Qed.

Lemma memory_widen_progress limit ts vars old fresh : memory_valid vars old -> memory_valid vars fresh ->
  rank_le (memory_rank ts vars (Memory.widen_with limit ts (Some old) (Some fresh))) (memory_rank ts vars (Some old)) /\
  (memory_rank ts vars (Memory.widen_with limit ts (Some old) (Some fresh))=memory_rank ts vars (Some old) ->
    memory_leb fresh old=true).
Proof.
  intros Hold Hfresh. rewrite memory_widen_rank. unfold memory_rank.
  assert (Hcells:forall x, In x vars ->
    rank_le (cell_rank ts vars (cell_widen_with limit ts (get (env old) x) (get (env fresh) x)))
      (cell_rank ts vars (get (env old) x)) /\
    (cell_rank ts vars (cell_widen_with limit ts (get (env old) x) (get (env fresh) x))=
      cell_rank ts vars (get (env old) x) -> cell_leb (get (env fresh) x) (get (env old) x)=true)).
  { intros x Hx. apply cell_widen_progress.
    - eapply memory_get_numeric_valid;exact Hold.
    - eapply memory_get_numeric_valid;exact Hfresh.
    - intros y Hy;exact (proj2(proj1 Hfresh) x y Hy). }
  assert (Hpairs:forall x, In x vars ->
    rank_le
      (rank_sum (fun y => pair_rank ts (pair_widen_with ts (get_pair (relational old) x y)
        (get_pair (relational fresh) x y))) vars)
      (rank_sum (fun y => pair_rank ts (get_pair (relational old) x y)) vars) /\
    (rank_sum (fun y => pair_rank ts (pair_widen_with ts (get_pair (relational old) x y)
        (get_pair (relational fresh) x y))) vars=
      rank_sum (fun y => pair_rank ts (get_pair (relational old) x y)) vars ->
      forall y, In y vars -> pair_leb (get_pair (relational fresh) x y) (get_pair (relational old) x y)=true)).
  { intros x Hx. apply progress_sum;intros y Hy;apply pair_widen_progress;eapply memory_get_pair_valid;exact Hfresh. }
  destruct (progress_add (progress_sum _ _ _ _ Hcells) (progress_sum _ _ _ _ Hpairs)) as [Hrank Hequal].
  split;[exact Hrank|]. intro Heq. destruct (Hequal Heq) as [Hc Hp].
  unfold memory_leb;apply Bool.andb_true_iff;split.
  - apply cells_leb_on_scope with (vars:=vars);[exact(proj1 Hfresh)|exact(proj1 Hold)|exact Hc].
  - apply pairs_leb_on_scope with (vars:=vars);[|intros x y Hx Hy;exact (Hp x Hx y Hy)].
    intros x y d Hd. destruct (proj2(proj2 Hold) x y d Hd) as [Hx [Hy Hvalid]];auto.
Qed.

Lemma rank_sum_second_zero {A} xs (f : A -> rank) :
  (forall x, In x xs -> fst(snd(f x))=0%N) -> fst(snd(rank_sum f xs))=0%N.
Proof.
  induction xs as [|x xs IH];intro H;[reflexivity|].
  change (fst(snd(f x))+fst(snd(rank_sum f xs))=0)%N.
  rewrite (H x (or_introl eq_refl)),IH;[reflexivity|intros;apply H;right;assumption].
Qed.

Lemma memory_rank_reachable ts vars a : fst(snd(memory_rank ts vars (Some a)))=0%N.
Proof.
  unfold memory_rank,rank_add;cbn [fst snd]. rewrite !rank_sum_second_zero;[reflexivity| |].
  - intros x Hx;apply rank_sum_second_zero;intros y Hy;reflexivity.
  - intros x Hx;reflexivity.
Qed.

Lemma rank_sum_first_zero {A} xs (f : A -> rank) :
  (forall x, In x xs -> fst(f x)=0%N) -> fst(rank_sum f xs)=0%N.
Proof.
  induction xs as [|x xs IH];intro H;[reflexivity|].
  change (fst(f x)+fst(rank_sum f xs)=0)%N.
  rewrite (H x (or_introl eq_refl)),IH;[reflexivity|intros;apply H;right;assumption].
Qed.

Lemma memory_rank_first_zero ts vars a : fst(memory_rank ts vars a)=0%N.
Proof.
  destruct a as [a|];[|reflexivity]. unfold memory_rank,rank_add;cbn [fst snd].
  rewrite !rank_sum_first_zero;[reflexivity| |].
  - intros x Hx;apply rank_sum_first_zero;intros y Hy;reflexivity.
  - intros x Hx;reflexivity.
Qed.

Theorem state_widen_progress limit ts vars old fresh : state_valid vars old -> state_valid vars fresh ->
  rank_le (memory_rank ts vars (Memory.widen_with limit ts old fresh)) (memory_rank ts vars old) /\
  (memory_rank ts vars (Memory.widen_with limit ts old fresh)=memory_rank ts vars old -> Memory.leb fresh old=true).
Proof.
  destruct old as [old|],fresh as [fresh|];intros Hold Hfresh.
  - apply memory_widen_progress;assumption.
  - split;[right;reflexivity|reflexivity].
  - apply strict_rank_progress.
    change (rank_lt (memory_rank ts vars (Some fresh)) (0%N,(1%N,(0%N,0%N)))).
    apply rank_lt_spec. rewrite memory_rank_first_zero,memory_rank_reachable;cbn [fst snd];intuition lia.
  - split;[right;reflexivity|reflexivity].
Qed.

Theorem state_widen_decreases limit ts vars old fresh : state_valid vars old -> state_valid vars fresh ->
  Memory.leb fresh old=false ->
  rank_lt (memory_rank ts vars (Memory.widen_with limit ts old fresh)) (memory_rank ts vars old).
Proof.
  intros Hold Hfresh Hnot. destruct (@state_widen_progress limit ts vars old fresh Hold Hfresh) as [[Hlt|Heq] Hcheck];
    [exact Hlt|rewrite (Hcheck Heq) in Hnot;discriminate].
Qed.

Definition direct_widening_step limit ts vars next old := state_valid vars old /\
  exists incoming, state_valid vars incoming /\ Memory.leb incoming old=false /\
    next=Memory.widen_with limit ts old incoming.

Theorem widening_stabilizes limit ts vars : well_founded (direct_widening_step limit ts vars).
Proof.
  eapply wf_incl with (R2:=fun a b => rank_lt (memory_rank ts vars a) (memory_rank ts vars b)).
  - intros next old [Hold [incoming [Hin [Hnot ->]]]];apply state_widen_decreases;assumption.
  - apply wf_inverse_image,rank_lt_wf.
Qed.
