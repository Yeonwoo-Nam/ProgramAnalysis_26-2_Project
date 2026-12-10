From DAnalyzer.Common Require Export ScalarCase.
From DAnalyzer.Project3.Skeleton Require Export Semantics.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition numeric := FValue.

Definition bottom := vbottom.

Definition constant := vconst.

Definition contains := vmem.

Definition memb := vmemb.

Definition single (a : numeric) := scalar_single (vs a).

Definition emptyb (a : numeric) := scalar_emptyb (vs a).

Definition canonical_set (r : RS.Residues) := match r with
| RS.RAll => RS.RAll | RS.RSet xs => RS.RSet (nodup Z.eq_dec xs) end.

Definition canonical (a : numeric) :=
  {|vr:=SplitResidues (canonical_set (rleft (vr a))) (canonical_set (rright (vr a)));
    vs:=vs a|}.

(* Applied to canonical unions only, so the threshold counts distinct residues.
   Each modulus component widens independently; RAll remains absorbing. *)
Definition residue_widen_limit : nat := 32%nat.

Definition cap_residue_set (limit : nat) (r : RS.Residues) := match r with
| RS.RAll => RS.RAll
| RS.RSet xs => if Nat.leb (List.length xs) limit then r else RS.RAll
end.

Definition cap_residues limit r := SplitResidues
  (cap_residue_set limit (rleft r)) (cap_residue_set limit (rright r)).

(* None preserves arbitrary finite unions. A configured ceiling applies only
   when this component grows; stable components are never saturated. *)
Definition widen_residue_set (limit : option nat) old fresh :=
  let joined:=canonical_set (RS.rjoin old fresh) in
  if RS.rleb fresh old then joined else
  match limit with None => joined | Some n => cap_residue_set n joined end.

Definition widen_residues limit old fresh := SplitResidues
  (widen_residue_set limit (rleft old) (rleft fresh))
  (widen_residue_set limit (rright old) (rright fresh)).

Definition residue_size modulus r := match r with
| RS.RAll => modulus | RS.RSet xs => Z.of_nat (List.length xs) end.

Definition capped_operation (op : Z -> RS.Residues -> RS.Residues -> RS.Residues) modulus a b :=
  if Z.leb (residue_size modulus a * residue_size modulus b) 4096
  then op modulus a b else RS.RAll.

Definition align_numeric a := match fi(vs a),fc(vs a) with
| IRange l u,Cong d r => if Z.ltb 0 d then
  {|vr:=vr a;vs:={|fi:=IRange (option_map (align_lower d r) l)
      (option_map (align_upper d r) u);fc:=fc(vs a)|}|} else a
| _,_ => a end.

Definition reduce a := match scalar_case(vs a) with
| SEmpty => bottom
| SSingleton k => if memb a k then constant k else bottom
| SUnknown => align_numeric a end.

Definition finite_values a l u := List.filter (memb a)
  (map (fun n => l+Z.of_nat n) (seq 0 (Z.to_nat (u-l+1)))).

Definition project_finite a := match fi(vs a) with
| IRange (Some l) (Some u) => if Z.leb l u && Z.leb (u-l) 256 then
    canonical {|vr:=RSet (finite_values a l u);vs:=vs a|} else a
| _ => a end.

Definition join a b := canonical
  {|vr:=rjoin (vr a) (vr b);vs:=sjoin (vs a) (vs b)|}.

Definition leb a b := emptyb a || (rleb (vr a) (vr b) && sleb (vs a) (vs b)).

Definition word_interval w :=
  if exact_integers w then itop else IRange (Some (-half w)) (Some (half w-1)).

Definition word_top w : numeric := {|vr:=RAll;vs:={|fi:=word_interval w;fc:=ctop|}|}.

Definition wrap_congruence w c := match c with
| CEmpty => CEmpty | Cong d r => cnorm (Z.gcd d (2*half w)) r end.

Definition wrapped w a := if exact_integers w then a else match single a with
| Some z => constant (wrap w z)
| None => if ileb (fi (vs a)) (word_interval w) then a else
    {|vr:=RAll;vs:={|fi:=word_interval w;fc:=wrap_congruence w (fc(vs a))|}|}
end.

Definition add a b := canonical
  {|vr:=SplitResidues
    (capped_operation RS.radd modulus_left (rleft(vr a)) (rleft(vr b)))
    (capped_operation RS.radd modulus_right (rright(vr a)) (rright(vr b)));
    vs:=sadd (vs a) (vs b)|}.

Definition neg a := canonical (vneg a).

Definition mul a b := canonical
  {|vr:=SplitResidues
    (capped_operation RS.rmul modulus_left (rleft(vr a)) (rleft(vr b)))
    (capped_operation RS.rmul modulus_right (rright(vr a)) (rright(vr b)));
    vs:=smul (vs a) (vs b)|}.

Definition comparison w op a b := match single a,single b with
| Some x,Some y => constant (binary w op x y)
| _,_ => bool_value end.

Definition binary_num w op a b := match op with
| Syntax.Add => wrapped w (add a b)
| Syntax.Sub => wrapped w (add a (neg b))
| Syntax.Mul => wrapped w (mul a b)
| _ => comparison w op a b end.

Definition restrict a i : numeric := project_finite (reduce {|vr:=vr a;vs:={|fi:=imeet (fi(vs a)) i;fc:=fc(vs a)|}|}).

Definition input_numeric w := restrict (word_top w) input_interval.

Definition widen_interval a b := match a,b with
| IEmpty,_ => b | _,IEmpty => a
| IRange l u,IRange l' u' =>
  IRange (if lower_le l l' then l else None) (if upper_le u' u then u else None)
end.

Definition widen a b :=
  let j:=sjoin (vs a) (vs b) in
  {|vr:=widen_residues (Some residue_widen_limit) (vr a) (vr b);
    vs:={|fi:=widen_interval (fi(vs a)) (fi j);fc:=fc j|}|}.

Fixpoint lower_threshold ts z := match ts with
| [] => None
| t::ts => let rest:=lower_threshold ts z in
  if Z.leb t z then Some (match rest with Some r => Z.max t r | None => t end) else rest end.

Fixpoint upper_threshold ts z := match ts with
| [] => None
| t::ts => let rest:=upper_threshold ts z in
  if Z.leb z t then Some (match rest with Some r => Z.min t r | None => t end) else rest end.

Definition threshold_interval ts a b := match a,b with
| IEmpty,_ => b | _,IEmpty => a
| IRange l u,IRange l' u' => IRange
    (if lower_le l l' then l else match l' with None => None | Some z => lower_threshold ts z end)
    (if upper_le u' u then u else match u' with None => None | Some z => upper_threshold ts z end)
end.

Definition widen_with limit ts a b := let j:=sjoin (vs a) (vs b) in
  {|vr:=widen_residues limit (vr a) (vr b);
    vs:={|fi:=threshold_interval ts (fi(vs a)) (fi j);fc:=fc j|}|}.

(* Lemmas and theorems. *)

Lemma bottom_empty z : ~contains bottom z.
Proof. intros [H _]. exact (rbottom_empty H). Qed.

Lemma constant_exact k z : contains (constant k) z -> z=k.
Proof. intros [_ [H _]]. apply iconst_exact,H. Qed.

Lemma single_sound a k z : single a=Some k -> contains a z -> z=k.
Proof. intros H [_ Hs]. eapply scalar_single_sound; eauto. Qed.

Lemma emptyb_sound a z : emptyb a=true -> ~contains a z.
Proof. intros H [_ Hs]. unfold emptyb in H. exact ((proj1 (scalar_emptyb_spec (vs a)) H) z Hs). Qed.

Lemma canonical_set_spec modulus r z :
  RS.rmem modulus (canonical_set r) z <-> RS.rmem modulus r z.
Proof. destruct r; cbn; [tauto|apply nodup_In]. Qed.

Lemma canonical_spec a z : contains (canonical a) z <-> contains a z.
Proof.
  unfold contains,vmem,rmem,canonical; cbn.
  rewrite !canonical_set_spec. tauto.
Qed.

Lemma cap_residue_set_sound limit modulus r z : RS.rmem modulus r z ->
  RS.rmem modulus (cap_residue_set limit r) z.
Proof.
  destruct r;cbn [cap_residue_set RS.rmem];[tauto|].
  destruct(Nat.leb _ _);cbn [RS.rmem];tauto.
Qed.

Lemma cap_residues_sound limit r z : rmem r z -> rmem (cap_residues limit r) z.
Proof. intros [Hl Hr];split;apply cap_residue_set_sound;assumption. Qed.

Lemma cap_residue_set_bounded limit r : match cap_residue_set limit r with
| RS.RAll => True | RS.RSet xs => (List.length xs<=limit)%nat end.
Proof.
  destruct r;cbn [cap_residue_set];[exact I|].
  destruct(Nat.leb (length elements) limit) eqn:H;[now apply Nat.leb_le in H|exact I].
Qed.

Lemma widen_residue_set_sound limit modulus old fresh z :
  RS.rmem modulus old z \/ RS.rmem modulus fresh z ->
  RS.rmem modulus (widen_residue_set limit old fresh) z.
Proof.
  intro H;assert (Hjoin:RS.rmem modulus (canonical_set(RS.rjoin old fresh)) z).
  { apply canonical_set_spec,RS.rjoin_sound,H. }
  unfold widen_residue_set;destruct(RS.rleb fresh old);[exact Hjoin|].
  destruct limit;[apply cap_residue_set_sound|];exact Hjoin.
Qed.

Lemma widen_residues_sound limit old fresh z : rmem old z \/ rmem fresh z ->
  rmem (widen_residues limit old fresh) z.
Proof. intros [[Hl Hr]|[Hl Hr]];split;apply widen_residue_set_sound;auto. Qed.

Lemma capped_operation_sound op modulus a b z : RS.rmem modulus (op modulus a b) z ->
  RS.rmem modulus (capped_operation op modulus a b) z.
Proof. unfold capped_operation;destruct (Z.leb _ _);cbn [RS.rmem];tauto. Qed.

Lemma align_numeric_sound a z : contains a z -> contains (align_numeric a) z.
Proof.
  intro Hfull. pose proof Hfull as [Hr [Hi Hc]]. unfold align_numeric.
  destruct (fi(vs a)) as [|l u]; [contradiction|].
  destruct (fc(vs a)) as [|d r]; [contradiction|].
  destruct (Z.ltb_spec 0 d); [|exact Hfull].
  split;[exact Hr|]. split;[|exact Hc].
  destruct l as [l|],u as [u|]; cbn [imem option_map] in *;
    split;try exact I; [eapply align_lower_le|eapply align_upper_ge|eapply align_lower_le|eapply align_upper_ge];tauto.
Qed.

Lemma align_numeric_reductive a z : contains (align_numeric a) z -> contains a z.
Proof.
  unfold align_numeric. destruct (fi(vs a)) as [|[l|] [u|]] eqn:Hi;
    destruct (fc(vs a)) as [|d r] eqn:Hc; try tauto;
    destruct (Z.ltb_spec 0 d); try tauto.
  all: intros [Hr [Hnew Hcon]];split;[exact Hr|].
  all: split;[|rewrite Hc;exact Hcon].
  all: rewrite Hi; cbn [fi vs imem option_map] in Hnew |- *;
    try pose proof (@align_lower_bounds d r l ltac:(assumption));
    try pose proof (@align_upper_bounds d r u ltac:(assumption));intuition lia.
Qed.

Lemma reduce_sound a z : contains a z -> contains (reduce a) z.
Proof.
  intro H. unfold reduce. destruct (scalar_case(vs a)) as [|k|] eqn:Hcase.
  - exfalso. eapply scalar_case_empty;[exact Hcase|exact(proj2 H)].
  - assert (z=k) by (apply (proj1 (@scalar_case_single (vs a) k Hcase z));exact(proj2 H)).
    subst. assert (Hm:memb a k=true) by (apply vmemb_spec,H). rewrite Hm. apply vconst_sound.
  - apply align_numeric_sound,H.
Qed.

Lemma reduce_reductive a z : contains (reduce a) z -> contains a z.
Proof.
  unfold reduce. destruct (scalar_case(vs a)) as [|k|] eqn:Hcase.
  - intro H;exfalso;exact (bottom_empty H).
  - destruct (memb a k) eqn:Hmem; [|intro H;exfalso;exact(bottom_empty H)].
    intro H. apply constant_exact in H;subst. apply vmemb_spec,Hmem.
  - apply align_numeric_reductive.
Qed.

Lemma finite_values_member a l u z : contains a z -> l<=z<=u -> In z (finite_values a l u).
Proof.
  intros H Hz. apply filter_In;split;[|apply vmemb_spec,H].
  apply in_map_iff. exists (Z.to_nat(z-l));split.
  - rewrite Z2Nat.id by lia. lia.
  - apply in_seq. split;[lia|]. apply Z2Nat.inj_lt;lia.
Qed.

Lemma project_finite_sound a z : contains a z -> contains (project_finite a) z.
Proof.
  intro H. unfold project_finite. destruct (fi(vs a)) as [|[l|] [u|]] eqn:Hi;try exact H.
  destruct (_ && _) eqn:Htest;[|exact H]. apply canonical_spec. split;[|exact(proj2 H)].
  apply rset_sound,finite_values_member;[exact H|].
  pose proof (proj1(proj2 H)) as Hz. rewrite Hi in Hz. exact Hz.
Qed.

Lemma projected_residues_le r zs : (forall z,In z zs -> rmem r z) -> residues_le (RSet zs) r.
Proof.
  intro H. split;intros z Hz;cbn [RSet rleft rright RS.rmem] in Hz;
    apply in_map_iff in Hz;destruct Hz as [n [He Hn]];
    eapply RS.rmem_same_mod;[exact He|exact(proj1(H n Hn))|exact He|exact(proj2(H n Hn))].
Qed.

Lemma project_finite_reductive a z : contains (project_finite a) z -> contains a z.
Proof.
  unfold project_finite. destruct (fi(vs a)) as [|[l|] [u|]] eqn:Hi;try tauto.
  destruct (_ && _);[|tauto]. rewrite canonical_spec.
  intros [Hr Hs]. split;[|exact Hs]. eapply residues_le_sound;[|exact Hr].
  apply projected_residues_le. intros n Hn. apply filter_In in Hn. destruct Hn as [_ Hm].
  apply vmemb_spec in Hm. exact(proj1 Hm).
Qed.

Lemma join_sound a b z : contains a z \/ contains b z -> contains (join a b) z.
Proof.
  intro H. apply canonical_spec. destruct H as [[Hr Hs]|[Hr Hs]];
    split; [apply rjoin_sound|apply sjoin_sound|apply rjoin_sound|apply sjoin_sound]; auto.
Qed.

Lemma leb_sound a b : leb a b=true -> forall z, contains a z -> contains b z.
Proof.
  unfold leb. rewrite Bool.orb_true_iff,Bool.andb_true_iff.
  intros [H|[Hr Hs]] z Hz; [exfalso;eapply emptyb_sound;eauto|].
  destruct Hz as [Hz Hn]. split.
  - eapply residues_le_sound; [apply rleb_sound; exact Hr|exact Hz].
  - eapply sleb_sound; eauto.
Qed.

Lemma word_interval_spec w z : imem (word_interval w) z <-> word w z.
Proof.
  unfold word_interval,word,exact_integers.
  destruct (Z.eqb_spec w exact_width); cbn [itop imem]; lia.
Qed.

Lemma word_top_sound w z : word w z -> contains (word_top w) z.
Proof. intro H. split; [apply rtop_sound|]. split; [apply word_interval_spec,H|apply ctop_sound]. Qed.

Lemma wrap_congruence_sound w c z : 1<=w -> cmem c z -> cmem (wrap_congruence w c) (wrap w z).
Proof.
  intros Hw H. destruct c as [|d r]; [contradiction|].
  apply cnorm_spec,cmem_divide. destruct H as [q Hq].
  destruct (Z.gcd_divide_l d (2*half w)) as [a Ha].
  destruct (Z.gcd_divide_r d (2*half w)) as [b Hb].
  pose proof (Z.div_mod (z+half w) (2*half w) ltac:(pose proof (half_positive Hw);lia)) as He.
  unfold wrap,exact_integers,exact_width.
  destruct (Z.eqb_spec w 0); [lia|].
  exists (q*a-(z+half w)/(2*half w)*b). nia.
Qed.

Lemma wrapped_sound w a z : 0<=w -> contains a z -> contains (wrapped w a) (wrap w z).
Proof.
  intros Hw Hz. unfold wrapped.
  destruct (exact_integers w) eqn:Hex.
  { unfold wrap. now rewrite Hex. }
  assert (Hpos:1<=w) by (unfold exact_integers,exact_width in Hex; apply Z.eqb_neq in Hex; lia).
  destruct (single a) as [k|] eqn:Hsingle.
  { assert (z=k) by (eapply single_sound;eauto). subst. apply vconst_sound. }
  destruct (ileb _ _) eqn:H.
  - assert (word w z) by (apply word_interval_spec; eapply ileb_sound; [exact H|exact (proj1 (proj2 Hz))]).
    rewrite wrap_small by assumption. exact Hz.
  - split; [apply rtop_sound|]. split.
    + apply word_interval_spec,wrap_word,Hw.
    + apply wrap_congruence_sound; [exact Hpos|exact (proj2 (proj2 Hz))].
Qed.

Lemma add_sound a b x y : contains a x -> contains b y -> contains (add a b) (x+y).
Proof.
  intros Hx Hy. assert (H:vmem (vadd a b) (x+y)) by (apply vadd_sound;assumption).
  destruct H as [[Hl Hr] Hs]. apply canonical_spec. split;[split;apply capped_operation_sound|];assumption.
Qed.

Lemma neg_sound a x : contains a x -> contains (neg a) (-x).
Proof. intro H;apply canonical_spec,vneg_sound,H. Qed.

Lemma mul_sound a b x y : contains a x -> contains b y -> contains (mul a b) (x*y).
Proof.
  intros Hx Hy. assert (H:vmem (vmul a b) (x*y)) by (apply vmul_sound;assumption).
  destruct H as [[Hl Hr] Hs]. apply canonical_spec. split;[split;apply capped_operation_sound|];assumption.
Qed.

Lemma comparison_sound w op a b x y :
  op<>Syntax.Add -> op<>Syntax.Sub -> op<>Syntax.Mul ->
  contains a x -> contains b y -> contains (comparison w op a b) (binary w op x y).
Proof.
  intros Ha Hs Hm Hx Hy. unfold comparison.
  destruct (single a) as [u|] eqn:Hu, (single b) as [v|] eqn:Hv.
  assert (x=u) by (eapply single_sound;eauto).
    assert (y=v) by (eapply single_sound;eauto). subst. apply vconst_sound.
  all: destruct op; cbn [binary]; try contradiction;
    repeat match goal with |- context[if ?b then _ else _] => destruct b end;
    first [exact (bool_value_sound true)|exact (bool_value_sound false)].
Qed.

Lemma binary_num_sound w op a b x y : 0<=w -> contains a x -> contains b y ->
  contains (binary_num w op a b) (binary w op x y).
Proof.
  intros Hw Hx Hy. destruct op; cbn [binary_num];
    try (apply comparison_sound; congruence).
  - apply wrapped_sound; [exact Hw|apply add_sound;assumption].
  - apply wrapped_sound; [exact Hw|]. change (contains (add a (neg b)) (x + -y)).
    apply add_sound; [exact Hx|apply neg_sound,Hy].
  - apply wrapped_sound; [exact Hw|apply mul_sound;assumption].
Qed.

Lemma restrict_sound a i z : contains a z -> imem i z -> contains (restrict a i) z.
Proof. intros [Hr [Hi Hc]] H. apply project_finite_sound,reduce_sound. split;[exact Hr|]. split;[apply imeet_spec;auto|exact Hc]. Qed.

Lemma restrict_reductive a i z : contains (restrict a i) z -> contains a z.
Proof. intro H. apply project_finite_reductive,reduce_reductive in H. destruct H as [Hr [Hi Hc]]. apply imeet_spec in Hi. split;[exact Hr|split;tauto]. Qed.

Lemma widen_interval_sound a b z : imem b z -> imem (widen_interval a b) z.
Proof.
  destruct a as [|[l|] [u|]],b as [|[p|] [q|]]; cbn; try tauto;
    repeat match goal with |- context[Z.leb ?x ?y] => destruct (Z.leb_spec x y) end;
    cbn; intuition lia.
Qed.

Lemma widen_sound a b z : contains a z \/ contains b z -> contains (widen a b) z.
Proof.
  intro H. pose proof (join_sound H) as [_ [Hi Hc]].
  split;[apply widen_residues_sound;destruct H as [[Hr _]|[Hr _]];auto|].
  split;[apply widen_interval_sound,Hi|exact Hc].
Qed.

Lemma lower_threshold_sound ts z : match lower_threshold ts z with Some r => r<=z | None => True end.
Proof.
  induction ts as [|t ts IH]; cbn; [exact I|]. destruct (Z.leb_spec t z);
    destruct (lower_threshold ts z); cbn in *; try lia; apply Z.max_lub;assumption.
Qed.

Lemma upper_threshold_sound ts z : match upper_threshold ts z with Some r => z<=r | None => True end.
Proof.
  induction ts as [|t ts IH]; cbn; [exact I|]. destruct (Z.leb_spec z t);
    destruct (upper_threshold ts z); cbn in *; try lia; apply Z.min_glb;assumption.
Qed.

Lemma threshold_interval_sound ts a b z : imem b z -> imem (threshold_interval ts a b) z.
Proof.
  destruct a as [|l u],b as [|l' u']; cbn [threshold_interval imem]; try tauto.
  intros [Hl Hu]. split.
  - destruct (lower_le l l') eqn:H.
    + destruct l as [l|],l' as [l'|]; cbn [lower_le imem] in *;try discriminate;try exact I.
      apply Z.leb_le in H. lia.
    + destruct l' as [l'|]; [|exact I]. pose proof (lower_threshold_sound ts l') as Ht.
      destruct (lower_threshold ts l');cbn in *;intuition lia.
  - destruct (upper_le u' u) eqn:H.
    + destruct u as [u|],u' as [u'|]; cbn [upper_le imem] in *;try discriminate;try exact I.
      apply Z.leb_le in H. lia.
    + destruct u' as [u'|]; [|exact I]. pose proof (upper_threshold_sound ts u') as Ht.
      destruct (upper_threshold ts u');cbn in *;intuition lia.
Qed.

Lemma widen_with_sound limit ts a b z : contains a z \/ contains b z -> contains (widen_with limit ts a b) z.
Proof.
  intro H. pose proof (join_sound H) as [_ [Hi Hc]].
  split;[apply widen_residues_sound;destruct H as [[Hr _]|[Hr _]];auto|].
  split;[apply threshold_interval_sound,Hi|exact Hc].
Qed.
