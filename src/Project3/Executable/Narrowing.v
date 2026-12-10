From DAnalyzer.Project3.Executable Require Export SolverCorrect.
From Stdlib Require Import SetoidList Program.Wf Wellfounded.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Residues descend by intersection; interval narrowing fills infinite bounds.
   Congruences, location sets and undefinedness remain fixed. *)
Definition bounded_residues modulus xs :=
  nodup Z.eq_dec (RS.residue_elements modulus (RS.RSet xs)).
Definition residue_intersection xs ys :=
  List.filter (fun x => existsb (Z.eqb x) ys) (nodup Z.eq_dec xs).
Definition narrow_residue_set modulus old fresh := match old,fresh with
| RS.RAll,RS.RAll => RS.RAll
| RS.RAll,RS.RSet ys => RS.RSet (bounded_residues modulus ys)
| RS.RSet xs,RS.RAll => RS.RSet xs
| RS.RSet xs,RS.RSet ys => RS.RSet (residue_intersection xs ys)
end.
Definition narrow_residues old fresh := SplitResidues
  (narrow_residue_set modulus_left (rleft old) (rleft fresh))
  (narrow_residue_set modulus_right (rright old) (rright fresh)).

Definition narrow_interval old fresh := match old,fresh with
| IEmpty,_ | _,IEmpty => IEmpty
| IRange l u,IRange l' u' => inormalize (IRange
    (match l with Some _ => l | None => l' end)
    (match u with Some _ => u | None => u' end))
end.

Definition narrow_scalar old fresh :=
  {|fi:=narrow_interval (fi old) (fi fresh);fc:=fc old|}.
Definition narrow_numeric old fresh :=
  {|vr:=narrow_residues (vr old) (vr fresh);vs:=narrow_scalar (vs old) (vs fresh)|}.
Definition narrow_cell old fresh :=
  Cell (may_undef old) (narrow_numeric (numbers old) (numbers fresh)) (locations old).
Definition narrow_pair old fresh := PairInfo
  (narrow_scalar (sum_info old) (sum_info fresh))
  (narrow_scalar (diff_info old) (diff_info fresh)).
Definition narrow_memory old fresh := AM
  (SMap.mapi (fun x v => narrow_cell v (get (env fresh) x)) (env old))
  (RMap.mapi (fun k v => narrow_pair v (get_pair (relational fresh) (fst k) (snd k))) (relational old)).
Definition narrow_state (old fresh : state) := match old,fresh with
| Some a,Some b => Some (narrow_memory a b) | _,_ => None end.
Definition narrow_invariant (old fresh : invariant) :=
  PMap.map2 narrow_state old fresh.

Definition interval_potential i : nat := match i with
| IEmpty => 0
| IRange l u => 1 + (match l with None => 1 | _ => 0 end) +
    (match u with None => 1 | _ => 0 end)
end.
Definition residue_potential modulus r := match r with
| RS.RAll => S(Z.to_nat modulus)
| RS.RSet xs => List.length(nodup Z.eq_dec xs) end.
Definition numeric_potential a := (interval_potential(fi(vs a)) +
  residue_potential modulus_left (rleft(vr a)) + residue_potential modulus_right (rright(vr a)))%nat.
Definition sum_nat {A} (f : A -> nat) xs := fold_right (fun x n => (f x+n)%nat) 0%nat xs.
Definition pair_potential d := (interval_potential (fi(sum_info d))+
  interval_potential (fi(diff_info d)))%nat.
Definition cells_potential vars a := sum_nat (fun x => numeric_potential(numbers(get (env a) x))) vars.
Definition pairs_potential vars a := sum_nat (fun x => sum_nat (fun y => pair_potential(get_pair(relational a)x y)) vars) vars.
Definition memory_potential vars a := (cells_potential vars a + pairs_potential vars a)%nat.
Definition state_potential vars a := match a with
| None => 0%nat | Some a => S(memory_potential vars a) end.
Definition narrowing_potential keys vars i := sum_nat (fun k => state_potential vars (PMap.find k i)) keys.

(* The finite support is taken from the actual widened result, independently
   of source validation. It is used only in erased termination proofs. *)
Definition memory_support vars a :=
  (forall x v, SMap.find x (env a)=Some v -> In x vars) /\
  (forall x y v, RMap.find (x,y) (relational a)=Some v -> In x vars /\ In y vars).
Definition narrowing_support keys vars i :=
  forall k a, PMap.find k i=Some a -> In k keys /\ memory_support vars a.
Definition narrowing_keys (i : invariant) := map fst (PMap.elements i).
Definition memory_variables a := map fst (SMap.elements (env a)) ++
  flat_map (fun binding => [fst(fst binding);snd(fst binding)]) (RMap.elements (relational a)).
Definition narrowing_variables (i : invariant) := flat_map (fun binding => memory_variables(snd binding)) (PMap.elements i).

(* Component sandwich laws and structural stabilization. *)
Lemma bounded_residues_spec modulus xs x : In x (bounded_residues modulus xs) <->
  0<=x<modulus /\ In x xs.
Proof.
  unfold bounded_residues;rewrite nodup_In;cbn [RS.residue_elements];rewrite filter_In.
  unfold RS.canonical_residueb;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;tauto.
Qed.
Lemma residue_intersection_spec xs ys x : In x (residue_intersection xs ys) <-> In x xs /\ In x ys.
Proof.
  unfold residue_intersection;rewrite filter_In,nodup_In;split.
  - intros [Hx Hy];apply existsb_exists in Hy;destruct Hy as [y [Hy Heq]];
      apply Z.eqb_eq in Heq;subst;auto.
  - intros [Hx Hy];split;[exact Hx|apply existsb_exists;exists x;split;[exact Hy|apply Z.eqb_refl]].
Qed.
Theorem narrow_residue_set_spec modulus old fresh z : 0<modulus ->
  (RS.rmem modulus (narrow_residue_set modulus old fresh) z <->
    RS.rmem modulus old z /\ RS.rmem modulus fresh z).
Proof.
  intro Hmod;destruct old as [|xs],fresh as [|ys];cbn [narrow_residue_set RS.rmem];try tauto.
  - rewrite bounded_residues_spec;pose proof(Z.mod_pos_bound z modulus Hmod);tauto.
  - apply residue_intersection_spec.
Qed.
Lemma narrow_residue_set_reductive modulus old fresh :
  RS.rleb (narrow_residue_set modulus old fresh) old=true.
Proof.
  destruct old as [|xs],fresh as [|ys];try reflexivity;[apply rs_leb_refl|].
  apply rs_leb_spec;intros x Hx;apply residue_intersection_spec in Hx;exact(proj1 Hx).
Qed.
Lemma narrow_residues_reductive old fresh : rleb (narrow_residues old fresh) old=true.
Proof. unfold rleb,narrow_residues;cbn [rleft rright];rewrite !narrow_residue_set_reductive;reflexivity. Qed.
Lemma narrow_residues_sound old fresh z : rmem old z -> rmem fresh z -> rmem (narrow_residues old fresh) z.
Proof.
  intros [Hl Hr] [Gl Gr];split;apply narrow_residue_set_spec;
    auto using modulus_left_positive,modulus_right_positive.
Qed.
Lemma narrow_residue_set_progress modulus old fresh : 0<modulus ->
  (residue_potential modulus (narrow_residue_set modulus old fresh)<=residue_potential modulus old)%nat /\
  (residue_potential modulus (narrow_residue_set modulus old fresh)=residue_potential modulus old ->
    RS.rleb old (narrow_residue_set modulus old fresh)=true).
Proof.
  intro Hmod;destruct old as [|xs],fresh as [|ys];cbn [narrow_residue_set residue_potential].
  - split;[lia|intros _;reflexivity].
  - rewrite nodup_fixed_point by apply NoDup_nodup.
    assert(Hvalid:forall x, In x (RS.residue_elements modulus (RS.RSet ys)) -> 0<=x<modulus).
    { intros x Hx;apply (@RS.residue_elements_spec modulus Hmod _ x) in Hx;exact(proj1 Hx). }
    pose proof(@residue_cardinality_bound modulus _ Hmod Hvalid) as Hb.
    fold (bounded_residues modulus ys) in Hb;split;[lia|intros;lia].
  - split;[lia|intros _;apply rs_leb_refl].
  - assert(Hnd:NoDup(residue_intersection xs ys)) by
      (apply NoDup_filter,NoDup_nodup).
    rewrite nodup_fixed_point by exact Hnd.
    assert(Hincl:incl (residue_intersection xs ys) (nodup Z.eq_dec xs)).
    { intros x Hx;apply nodup_In;apply residue_intersection_spec in Hx;exact(proj1 Hx). }
    assert(Hle:(length(residue_intersection xs ys)<=length(nodup Z.eq_dec xs))%nat)
      by (apply NoDup_incl_length;assumption).
    split;[exact Hle|intro E;apply rs_leb_spec].
    assert(Hreverse:incl (nodup Z.eq_dec xs) (residue_intersection xs ys)).
    { apply NoDup_length_incl;[exact Hnd|lia|exact Hincl]. }
    intros x Hx;apply Hreverse,nodup_In,Hx.
Qed.

Theorem residue_narrowing_stabilizes modulus : 0<modulus ->
  well_founded (fun next old => exists fresh,
    next=narrow_residue_set modulus old fresh /\ RS.rleb old next=false).
Proof.
  intro Hmod;apply(well_founded_lt_compat _ (residue_potential modulus)).
  intros next old [fresh [-> Hnot]].
  destruct(@narrow_residue_set_progress modulus old fresh Hmod) as [Hle Heq].
  destruct(Nat.eq_dec (residue_potential modulus(narrow_residue_set modulus old fresh))
    (residue_potential modulus old)) as [E|E];[specialize(Heq E);congruence|lia].
Qed.

Lemma narrow_interval_sound old fresh z : imem old z -> imem fresh z ->
  imem (narrow_interval old fresh) z.
Proof.
  destruct old as [|[l|] [u|]],fresh as [|[l'|] [u'|]];
    cbn [narrow_interval imem];try tauto;
    intros Ho Hf;apply inormalize_spec;cbn [imem];tauto.
Qed.

Lemma narrow_interval_reductive old fresh : ileb (narrow_interval old fresh) old=true.
Proof.
  destruct old as [|[l|] [u|]],fresh as [|[l'|] [u'|]];
    cbn [narrow_interval inormalize ileb lower_le upper_le];try reflexivity;
    repeat rewrite Z.leb_refl;cbn;try reflexivity;
    destruct (Z.leb _ _);cbn [ileb lower_le upper_le];rewrite ?Z.leb_refl;reflexivity.
Qed.

Theorem narrow_interval_sandwich old fresh : interval_le fresh old ->
  interval_le fresh (narrow_interval old fresh) /\ interval_le (narrow_interval old fresh) old.
Proof.
  intro H;split.
  - intros z Hz;apply narrow_interval_sound;[apply H|];exact Hz.
  - intros z Hz;eapply ileb_sound;[apply narrow_interval_reductive|exact Hz].
Qed.

Lemma narrow_interval_progress old fresh :
  (interval_potential(narrow_interval old fresh)<=interval_potential old)%nat /\
  (interval_potential(narrow_interval old fresh)=interval_potential old -> narrow_interval old fresh=old).
Proof.
  destruct old as [|[l|] [u|]],fresh as [|[l'|] [u'|]];
    cbn [narrow_interval inormalize interval_potential];try (split;[lia|reflexivity]);
    try (split;[lia|discriminate]);
    destruct (Z.leb _ _);cbn [interval_potential];split;try lia;try reflexivity;discriminate.
Qed.

Lemma sum_nat_progress {A} (xs : list A) f g :
  (forall x, In x xs -> (f x<=g x)%nat) ->
  (sum_nat f xs<=sum_nat g xs)%nat /\
  (sum_nat f xs=sum_nat g xs -> forall x, In x xs -> f x=g x).
Proof.
  intro H;induction xs as [|x xs IH];cbn [sum_nat fold_right];[split;[lia|intros E x Hx;contradiction]|].
  assert (Hx:=H x (or_introl eq_refl)).
  destruct IH as [Hle Heq];[intros y Hy;apply H;right;exact Hy|].
  fold (sum_nat f xs) (sum_nat g xs).
  split;[lia|]. intros E y [<-|Hy];[lia|apply Heq;[lia|exact Hy]].
Qed.

Lemma narrow_scalar_reductive a b : sleb (narrow_scalar a b) a=true.
Proof. unfold sleb,narrow_scalar;cbn [fi fc];rewrite narrow_interval_reductive,cleb_refl;reflexivity. Qed.
Lemma narrow_numeric_reductive a b : Scalar.leb (narrow_numeric a b) a=true.
Proof.
  unfold Scalar.leb,narrow_numeric;cbn [vr vs];rewrite narrow_residues_reductive,narrow_scalar_reductive;apply Bool.orb_true_r.
Qed.
Lemma narrow_cell_reductive a b : cell_leb (narrow_cell a b) a=true.
Proof.
  unfold cell_leb,narrow_cell;cbn [may_undef numbers locations];rewrite narrow_numeric_reductive.
  destruct (may_undef a);cbn [implb Bool.andb_true_l];apply forallb_forall;intros x Hx;apply string_mem_spec,Hx.
Qed.
Lemma narrow_pair_reductive a b : pair_leb (narrow_pair a b) a=true.
Proof.
  unfold pair_leb,narrow_pair;cbn [sum_info diff_info];rewrite !narrow_scalar_reductive;reflexivity.
Qed.

Lemma narrow_numeric_sound old fresh z : contains old z -> contains fresh z -> contains(narrow_numeric old fresh)z.
Proof.
  intros [Hr [Hi Hc]] [Gr [Gi Gc]];split;[apply narrow_residues_sound;assumption|].
  split;[apply narrow_interval_sound;assumption|exact Hc].
Qed.
Lemma narrow_cell_sound a b v : cell_mem a v -> cell_mem b v -> cell_mem (narrow_cell a b) v.
Proof.
  destruct v as [[z|x]|];cbn [cell_mem narrow_cell];try tauto;apply narrow_numeric_sound.
Qed.
Lemma narrow_pair_sound a b u v : pair_mem a u v -> pair_mem b u v -> pair_mem (narrow_pair a b) u v.
Proof.
  intros [[Hs Hcs] [Hd Hcd]] [[Gs _] [Gd _]].
  split;split;cbn [narrow_pair sum_info diff_info narrow_scalar fi fc];auto using narrow_interval_sound.
Qed.

Lemma narrow_cell_find old fresh x :
  SMap.find x (env(narrow_memory old fresh))=
  option_map (fun v => narrow_cell v (get(env fresh)x)) (SMap.find x (env old)).
Proof. unfold narrow_memory;cbn [env];apply SF.mapi_o;intros;subst;reflexivity. Qed.
Lemma narrow_pair_find old fresh x y :
  RMap.find (x,y) (relational(narrow_memory old fresh))=
  option_map (fun v => narrow_pair v (get_pair(relational fresh)x y)) (RMap.find (x,y) (relational old)).
Proof.
  unfold narrow_memory;cbn [relational]. rewrite RF.mapi_o;[reflexivity|].
  intros [a b] [c d] v [-> ->];reflexivity.
Qed.
Lemma narrow_invariant_find old fresh k :
  PMap.find k (narrow_invariant old fresh)=narrow_state (PMap.find k old) (PMap.find k fresh).
Proof. unfold narrow_invariant;apply PF.map2_1bis;reflexivity. Qed.

Lemma narrow_memory_reductive old fresh : memory_leb (narrow_memory old fresh) old=true.
Proof.
  apply memory_leb_spec;split.
  - intro x;unfold get;rewrite narrow_cell_find.
    destruct (SMap.find x (env old));[apply narrow_cell_reductive|apply cell_leb_refl].
  - intros x y;unfold get_pair at 1 2;rewrite narrow_pair_find.
    destruct (RMap.find (x,y) (relational old));[apply narrow_pair_reductive|apply pair_leb_refl].
Qed.
Lemma narrow_state_reductive old fresh : Memory.leb (narrow_state old fresh) old=true.
Proof. destruct old,fresh;try reflexivity;apply narrow_memory_reductive. Qed.
Theorem narrow_invariant_reductive old fresh : included (narrow_invariant old fresh) old=true.
Proof.
  unfold included,p_forall;apply forallb_forall;intros [k a] Ha;cbn.
  assert (Hfind:PMap.find k (narrow_invariant old fresh)=Some a).
  { apply PMap.find_1,PMap.elements_2,InA_alt;exists(k,a);split;[split;[split;reflexivity|reflexivity]|exact Ha]. }
  rewrite narrow_invariant_find in Hfind.
  pose proof (narrow_state_reductive (PMap.find k old) (PMap.find k fresh)) as H;now rewrite Hfind in H.
Qed.

Lemma narrow_memory_sound old fresh m : represents old m -> represents fresh m ->
  represents (narrow_memory old fresh) m.
Proof.
  intros [Hc Hp] [Gc Gp];split.
  - intro x;unfold get;rewrite narrow_cell_find.
    specialize(Hc x);unfold get in Hc.
    destruct(SMap.find x (env old));[apply narrow_cell_sound;[exact Hc|apply Gc]|exact Hc].
  - intros x y u v Hx Hy;unfold get_pair at 1;rewrite narrow_pair_find.
    specialize(Hp x y u v Hx Hy);unfold get_pair in Hp.
    destruct(RMap.find(x,y)(relational old));[apply narrow_pair_sound;[exact Hp|apply Gp;assumption]|exact Hp].
Qed.
Theorem narrow_invariant_sound old fresh p m :
  gamma (lookup_state old p) m -> gamma (lookup_state fresh p) m ->
  gamma (lookup_state (narrow_invariant old fresh) p) m.
Proof.
  unfold lookup_state;rewrite narrow_invariant_find.
  destruct(PMap.find (point_key p) old), (PMap.find (point_key p) fresh);
    cbn [gamma narrow_state];try tauto;apply narrow_memory_sound.
Qed.

Theorem narrow_invariant_sandwich old fresh :
  (forall p m, gamma(lookup_state fresh p)m -> gamma(lookup_state old p)m) ->
  (forall p m, gamma(lookup_state fresh p)m -> gamma(lookup_state(narrow_invariant old fresh)p)m) /\
  (forall p m, gamma(lookup_state(narrow_invariant old fresh)p)m -> gamma(lookup_state old p)m).
Proof.
  intro H;split.
  - intros p m Hm;apply narrow_invariant_sound;[apply H|];exact Hm.
  - apply included_sound,narrow_invariant_reductive.
Qed.

Lemma narrow_numeric_progress old fresh :
  (numeric_potential(narrow_numeric old fresh)<=numeric_potential old)%nat /\
  (numeric_potential(narrow_numeric old fresh)=numeric_potential old -> Scalar.leb old(narrow_numeric old fresh)=true).
Proof.
  destruct old as [[rl rr] [i c]],fresh as [[fl fr] [j d]].
  unfold numeric_potential;cbn [narrow_numeric narrow_scalar narrow_residues vr vs fi rleft rright].
  destruct(narrow_interval_progress i j) as [Hi Ei].
  destruct(@narrow_residue_set_progress modulus_left rl fl modulus_left_positive) as [Hl El].
  destruct(@narrow_residue_set_progress modulus_right rr fr modulus_right_positive) as [Hr Er].
  split;[lia|intro E].
  unfold Scalar.leb;apply Bool.orb_true_iff;right;apply Bool.andb_true_iff;split.
  - unfold rleb,narrow_numeric,narrow_residues;cbn [vr rleft rright].
    rewrite El,Er;try lia;reflexivity.
  - unfold narrow_numeric,narrow_scalar;cbn [vs fi fc];rewrite Ei;[apply sleb_refl|lia].
Qed.
Lemma narrow_cell_progress old fresh :
  (numeric_potential(numbers(narrow_cell old fresh))<=numeric_potential(numbers old))%nat /\
  (numeric_potential(numbers(narrow_cell old fresh))=numeric_potential(numbers old) ->
    cell_leb old (narrow_cell old fresh)=true).
Proof.
  destruct(narrow_numeric_progress (numbers old)(numbers fresh)) as [Hle Heq];split;[exact Hle|].
  intro H;unfold cell_leb,narrow_cell;cbn [numbers may_undef locations];rewrite (Heq H).
  destruct(may_undef old);cbn [implb Bool.andb_true_l];apply forallb_forall;intros x Hx;apply string_mem_spec,Hx.
Qed.
Lemma narrow_pair_progress old fresh :
  (pair_potential(narrow_pair old fresh)<=pair_potential old)%nat /\
  (pair_potential(narrow_pair old fresh)=pair_potential old -> pair_leb old (narrow_pair old fresh)=true).
Proof.
  destruct old as [[i c] [j d]],fresh as [[i' c'] [j' d']].
  unfold pair_potential;cbn [narrow_pair narrow_scalar sum_info diff_info fi].
  destruct(narrow_interval_progress i i') as [Hi Ei],(narrow_interval_progress j j') as [Hj Ej].
  split;[lia|]. intro H;unfold narrow_pair,narrow_scalar;cbn [sum_info diff_info fi fc].
  rewrite Ei,Ej;try lia;apply pair_leb_refl.
Qed.

Lemma narrow_memory_support vars old fresh : memory_support vars old ->
  memory_support vars (narrow_memory old fresh).
Proof.
  intros [Hc Hp];split;intros.
  - rewrite narrow_cell_find in H;destruct(SMap.find x (env old)) eqn:Hx;[eapply Hc;exact Hx|discriminate].
  - rewrite narrow_pair_find in H;destruct(RMap.find(x,y)(relational old)) eqn:Hx;[eapply Hp;exact Hx|discriminate].
Qed.
Lemma narrow_invariant_support keys vars old fresh : narrowing_support keys vars old ->
  narrowing_support keys vars (narrow_invariant old fresh).
Proof.
  intros H k a Hk;rewrite narrow_invariant_find in Hk.
  destruct(PMap.find k old) as [o|] eqn:Ho,(PMap.find k fresh) as [f|];try discriminate.
  inversion Hk;subst. destruct(H k o Ho) as [Hin Hs];split;[exact Hin|apply narrow_memory_support,Hs].
Qed.

Lemma narrow_memory_progress vars old fresh : memory_support vars old ->
  (memory_potential vars (narrow_memory old fresh)<=memory_potential vars old)%nat /\
  (memory_potential vars (narrow_memory old fresh)=memory_potential vars old ->
    memory_leb old (narrow_memory old fresh)=true).
Proof.
  intros [Hcells Hpairs].
  assert (Hc:forall x,
    (numeric_potential(numbers(get(env(narrow_memory old fresh))x))<=
      numeric_potential(numbers(get(env old)x)))%nat /\
    (numeric_potential(numbers(get(env(narrow_memory old fresh))x))=
      numeric_potential(numbers(get(env old)x)) ->
      cell_leb(get(env old)x)(get(env(narrow_memory old fresh))x)=true)).
  { intro x;unfold get;rewrite narrow_cell_find;destruct(SMap.find x (env old));cbn [option_map default_cell];
      [apply narrow_cell_progress|split;[lia|intros;apply cell_leb_refl]]. }
  assert (Hp:forall x y,
    (pair_potential(get_pair(relational(narrow_memory old fresh))x y)<=
      pair_potential(get_pair(relational old)x y))%nat /\
    (pair_potential(get_pair(relational(narrow_memory old fresh))x y)=
      pair_potential(get_pair(relational old)x y) ->
      pair_leb(get_pair(relational old)x y)(get_pair(relational(narrow_memory old fresh))x y)=true)).
  { intros x y;unfold get_pair;rewrite narrow_pair_find;destruct(RMap.find(x,y)(relational old));cbn [option_map];
      [apply narrow_pair_progress|split;[lia|intros;apply pair_leb_refl]]. }
  pose proof(@sum_nat_progress _ vars _ _ (fun x Hx => proj1(Hc x))) as [Hcle Hceq].
  assert (Hrow:forall x, (sum_nat (fun y => pair_potential(get_pair(relational(narrow_memory old fresh))x y)) vars<=
    sum_nat (fun y => pair_potential(get_pair(relational old)x y)) vars)%nat /\
    (sum_nat (fun y => pair_potential(get_pair(relational(narrow_memory old fresh))x y)) vars=
    sum_nat (fun y => pair_potential(get_pair(relational old)x y)) vars ->
    forall y, In y vars -> pair_leb(get_pair(relational old)x y)(get_pair(relational(narrow_memory old fresh))x y)=true)).
  { intro x;destruct(@sum_nat_progress _ vars _ _ (fun y Hy => proj1(Hp x y))) as [Hle Heq].
    split;[exact Hle|intros E y Hy;apply(proj2(Hp x y)),Heq;assumption]. }
  pose proof(@sum_nat_progress _ vars _ _ (fun x Hx => proj1(Hrow x))) as [Hple Hpeq].
  fold (cells_potential vars (narrow_memory old fresh)) (cells_potential vars old) in Hcle,Hceq.
  change (pairs_potential vars (narrow_memory old fresh)<=pairs_potential vars old)%nat in Hple.
  change (pairs_potential vars (narrow_memory old fresh)=pairs_potential vars old ->
    forall x, In x vars ->
    sum_nat (fun y => pair_potential(get_pair(relational(narrow_memory old fresh))x y)) vars=
    sum_nat (fun y => pair_potential(get_pair(relational old)x y)) vars) in Hpeq.
  unfold memory_potential;split;[lia|]. intro E;apply memory_leb_spec;split.
  - intro x;destruct(in_dec string_dec x vars) as [Hin|Hout].
    + apply(proj2(Hc x)),Hceq;[lia|exact Hin].
    + assert (Hx:SMap.find x (env old)=None).
      { destruct(SMap.find x (env old)) eqn:Hx;[exfalso;apply Hout;eapply Hcells;exact Hx|reflexivity]. }
      unfold get;rewrite narrow_cell_find,Hx;apply cell_leb_refl.
  - intros x y;destruct(in_dec string_dec x vars) as [Hx|Hx],(in_dec string_dec y vars) as [Hy|Hy].
    { apply(proj2(Hrow x));[apply Hpeq;[lia|exact Hx]|exact Hy]. }
    all: assert (Hxy:RMap.find(x,y)(relational old)=None) by
      (destruct(RMap.find(x,y)(relational old)) eqn:Hxy;[exfalso;destruct(Hpairs x y p Hxy);contradiction|reflexivity]);
      unfold get_pair;rewrite narrow_pair_find,Hxy;apply pair_leb_refl.
Qed.

Lemma narrow_state_progress vars old fresh :
  (match old with Some a => memory_support vars a | None => True end) ->
  (state_potential vars (narrow_state old fresh)<=state_potential vars old)%nat /\
  (state_potential vars (narrow_state old fresh)=state_potential vars old ->
    Memory.leb old (narrow_state old fresh)=true).
Proof.
  destruct old as [old|],fresh as [fresh|];cbn [narrow_state state_potential Memory.leb];
    intro Hs;try (split;[lia|intros;reflexivity]);try (split;[lia|discriminate]).
  destruct(@narrow_memory_progress vars old fresh Hs) as [Hle Heq].
  split;[lia|intro H;apply Heq;lia].
Qed.

Lemma narrow_invariant_progress keys vars old fresh : narrowing_support keys vars old ->
  (narrowing_potential keys vars (narrow_invariant old fresh)<=narrowing_potential keys vars old)%nat /\
  (narrowing_potential keys vars (narrow_invariant old fresh)=narrowing_potential keys vars old ->
    included old (narrow_invariant old fresh)=true).
Proof.
  intro Hs.
  assert (Hp:forall k,
    (state_potential vars (PMap.find k (narrow_invariant old fresh))<=state_potential vars (PMap.find k old))%nat /\
    (state_potential vars (PMap.find k (narrow_invariant old fresh))=state_potential vars (PMap.find k old) ->
      Memory.leb (PMap.find k old) (PMap.find k (narrow_invariant old fresh))=true)).
  { intro k;rewrite narrow_invariant_find;apply narrow_state_progress.
    destruct(PMap.find k old) eqn:Hk;[exact(proj2(Hs k a Hk))|exact I]. }
  destruct(@sum_nat_progress _ keys _ _ (fun k Hk => proj1(Hp k))) as [Hle Heq].
  split;[exact Hle|intro E]. unfold included,p_forall;apply forallb_forall;intros [k a] Ha;cbn.
  assert (Hk:PMap.find k old=Some a).
  { apply PMap.find_1,PMap.elements_2,InA_alt;exists(k,a);split;[split;[split;reflexivity|reflexivity]|exact Ha]. }
  pose proof(proj2(Hp k) (Heq E k (proj1(Hs k a Hk)))) as H;now rewrite Hk in H.
Qed.

Theorem narrow_invariant_decreases keys vars old fresh : narrowing_support keys vars old ->
  included old (narrow_invariant old fresh)=false ->
  (narrowing_potential keys vars (narrow_invariant old fresh)<narrowing_potential keys vars old)%nat.
Proof.
  intros Hs Hnot;destruct(@narrow_invariant_progress keys vars old fresh Hs) as [Hle Heq].
  destruct(Nat.eq_dec (narrowing_potential keys vars (narrow_invariant old fresh))
    (narrowing_potential keys vars old));[specialize(Heq e);congruence|lia].
Qed.

Lemma memory_variables_support a : memory_support (memory_variables a) a.
Proof.
  split.
  - intros x v Hx;apply in_or_app;left;apply in_map_iff;exists(x,v);split;[reflexivity|].
    apply SMap.find_2,SMap.elements_1 in Hx;apply InA_alt in Hx.
    destruct Hx as [[y u] [He Hin]];change(x=y /\ v=u) in He;destruct He as [-> ->];exact Hin.
  - intros x y v Hxy;assert(Hin:In((x,y),v)(RMap.elements(relational a))).
    { apply RMap.find_2,RMap.elements_1 in Hxy;apply InA_alt in Hxy.
      destruct Hxy as [[[p q] u] [He Hin]];change((x=p /\ y=q) /\ v=u) in He;
        destruct He as [[-> ->] ->];exact Hin. }
    split;apply in_or_app;right;apply in_flat_map;exists((x,y),v);split;[exact Hin|left;reflexivity|exact Hin|right;left;reflexivity].
Qed.
Lemma narrowing_initial_support i : narrowing_support (narrowing_keys i) (narrowing_variables i) i.
Proof.
  intros k a Hk;pose proof(@p_elements_find _ i k a Hk) as Hin;split.
  - unfold narrowing_keys;apply in_map_iff;exists(k,a);split;[reflexivity|exact Hin].
  - destruct(memory_variables_support a) as [Hc Hp];split.
    + intros x v Hx;unfold narrowing_variables;apply in_flat_map;exists(k,a);split;[exact Hin|apply Hc with(v:=v),Hx].
    + intros x y v Hxy;destruct(Hp x y v Hxy) as [Hx Hy];split;
        unfold narrowing_variables;apply in_flat_map;exists(k,a);split;try exact Hin;assumption.
Qed.

(* F recomputes all incoming contributions, without widening. No monotonicity
   hypothesis on the precision heuristics is needed: local simulation proves
   directly that F takes reachable-state covers to reachable-state covers. *)
Definition add_incoming i (contribution : point*state) :=
  let '(p,a):=contribution in put i p (Memory.join (lookup_state i p) a).
Definition incoming w c entry vars old :=
  fold_left add_incoming
    (flat_map (fun p => successors w c p (lookup_state old p)) (points c))
    (put (PMap.empty abstract_memory) entry (initial vars)).
Definition narrowing_step w c entry vars old :=
  narrow_invariant old (incoming w c entry vars old).
Definition covers_reachable w c entry i :=
  forall p m, reachable w c entry (p,m) -> gamma (lookup_state i p) m.

Lemma add_incoming_preserves i contribution p m : gamma (lookup_state i p) m ->
  gamma (lookup_state (add_incoming i contribution) p) m.
Proof.
  destruct contribution as [q a];intro H;unfold add_incoming.
  destruct(point_eq_dec p q) as [->|Hne];
    [rewrite lookup_put_same;apply Memory.join_sound;left;exact H|rewrite lookup_put_other by exact Hne;exact H].
Qed.
Lemma add_incoming_covers i p a m : gamma a m -> gamma (lookup_state(add_incoming i (p,a)) p) m.
Proof. intro H;unfold add_incoming;rewrite lookup_put_same;apply Memory.join_sound;right;exact H. Qed.
Lemma fold_incoming_preserves xs i p m : gamma (lookup_state i p) m ->
  gamma (lookup_state(fold_left add_incoming xs i) p) m.
Proof.
  revert i;induction xs as [|a xs IH];intros i H;[exact H|cbn [fold_left];apply IH,add_incoming_preserves,H].
Qed.
Lemma fold_incoming_covers xs i p a m : In(p,a)xs -> gamma a m ->
  gamma (lookup_state(fold_left add_incoming xs i)p)m.
Proof.
  revert i;induction xs as [|[q b] xs IH];intros i Hin H;[contradiction|].
  cbn [fold_left];destruct Hin as [Heq|Hin].
  - inversion Heq;subst;apply fold_incoming_preserves,add_incoming_covers,H.
  - apply IH;assumption.
Qed.

Theorem incoming_sound w c entry vars old : 0<=w -> covers_reachable w c entry old ->
  covers_reachable w c entry (incoming w c entry vars old).
Proof.
  intros Hw Hcover p m Hreach;unfold incoming.
  inversion Hreach;subst.
  - apply fold_incoming_preserves;rewrite lookup_put_same;apply initial_sound.
  - destruct s as [q n].
    destruct(@local_simulation w c q (lookup_state old q) n p m Hw (Hcover q n H) H0) as [b [Hb Hbm]].
    eapply fold_incoming_covers;[|exact Hbm].
    apply in_flat_map;exists q;split;[eapply step_source_in;exact H0|exact Hb].
Qed.
Theorem narrowing_step_sound w c entry vars old : 0<=w -> covers_reachable w c entry old ->
  covers_reachable w c entry (narrowing_step w c entry vars old).
Proof.
  intros Hw Hcover p m Hreach;apply narrow_invariant_sound;
    [apply Hcover|apply(@incoming_sound w c entry vars old Hw Hcover)];exact Hreach.
Qed.

Definition supported_invariant keys vars := {i : invariant | narrowing_support keys vars i}.
Definition supported_step w c entry source_vars keys vars (s : supported_invariant keys vars) : supported_invariant keys vars :=
  exist _ (narrowing_step w c entry source_vars (proj1_sig s))
    (@narrow_invariant_support keys vars (proj1_sig s)
      (incoming w c entry source_vars (proj1_sig s)) (proj2_sig s)).

Definition narrowing_transition keys vars (a b : supported_invariant keys vars) :=
  exists fresh, proj1_sig a=narrow_invariant (proj1_sig b) fresh /\
    included (proj1_sig b) (proj1_sig a)=false.
Theorem narrowing_stabilizes keys vars : well_founded (@narrowing_transition keys vars).
Proof.
  apply (well_founded_lt_compat _ (fun s : supported_invariant keys vars =>
    narrowing_potential keys vars (proj1_sig s))).
  intros a b [fresh [Hnext Hnot]];rewrite Hnext in *.
  apply narrow_invariant_decreases;[apply proj2_sig|exact Hnot].
Qed.

Section NarrowingIteration.
Variable (w : Z) (c : code) (entry : point) (source_vars : list string) (keys : list (Z*Z)) (vars : list string).
Program Fixpoint narrow_loop (s : supported_invariant keys vars)
  {measure (narrowing_potential keys vars (proj1_sig s))} : supported_invariant keys vars :=
  let next:=supported_step w c entry source_vars s in
  if Bool.bool_dec (included (proj1_sig s) (proj1_sig next)) true then s else narrow_loop next.
Next Obligation.
  unfold supported_step;cbn [proj1_sig];apply narrow_invariant_decreases;
    [apply proj2_sig|apply Bool.not_true_is_false;assumption].
Qed.
End NarrowingIteration.

Definition narrow w c entry vars i := proj1_sig
  (narrow_loop w c entry vars (exist _ i (narrowing_initial_support i))).

Lemma narrow_loop_equation w c entry source_vars keys vars (s : supported_invariant keys vars) :
  narrow_loop w c entry source_vars s=
  let next:=supported_step w c entry source_vars s in
  if Bool.bool_dec (included (proj1_sig s) (proj1_sig next)) true
  then s else narrow_loop w c entry source_vars next.
Proof.
  unfold narrow_loop at 1;rewrite fix_sub_eq.
  - cbn beta zeta;fold(@narrow_loop w c entry source_vars keys vars).
    destruct(Bool.bool_dec _ true);reflexivity.
  - intros x f g Hfg;cbn beta zeta;destruct(Bool.bool_dec _ true);[reflexivity|apply Hfg].
Qed.

Theorem narrow_loop_preserves w c entry source_vars keys vars (P : invariant -> Prop) :
  (forall i, P i -> P(narrowing_step w c entry source_vars i)) ->
  forall (s : supported_invariant keys vars), P(proj1_sig s) ->
    P(proj1_sig(narrow_loop w c entry source_vars s)).
Proof.
  intros Hstep s;induction s as [s IH] using
    (well_founded_induction (well_founded_ltof _ (fun s : supported_invariant keys vars =>
      narrowing_potential keys vars (proj1_sig s))));intro HP.
  rewrite narrow_loop_equation;cbn beta zeta;
    destruct(Bool.bool_dec (included (proj1_sig s) (proj1_sig(supported_step w c entry source_vars s))) true) as [Hyes|Hno];[exact HP|].
  apply IH;[apply narrow_loop_obligation_1,Hno|apply Hstep,HP].
Qed.

Theorem narrow_loop_stabilizes w c entry source_vars keys vars (s : supported_invariant keys vars) :
  let out:=proj1_sig(narrow_loop w c entry source_vars s) in
  included out (narrowing_step w c entry source_vars out)=true.
Proof.
  induction s as [s IH] using
    (well_founded_induction (well_founded_ltof _ (fun s : supported_invariant keys vars =>
      narrowing_potential keys vars (proj1_sig s)))).
  rewrite narrow_loop_equation;cbn beta zeta;
    destruct(Bool.bool_dec (included (proj1_sig s) (proj1_sig(supported_step w c entry source_vars s))) true) as [Hyes|Hno];[exact Hyes|].
  apply IH,narrow_loop_obligation_1,Hno.
Qed.

Theorem narrow_stabilizes w c entry vars i :
  let out:=narrow w c entry vars i in
  included out (narrowing_step w c entry vars out)=true /\
  included (narrowing_step w c entry vars out) out=true.
Proof. split;[apply narrow_loop_stabilizes|apply narrow_invariant_reductive]. Qed.

Theorem narrow_sound w c entry vars i : 0<=w -> covers_reachable w c entry i ->
  covers_reachable w c entry (narrow w c entry vars i).
Proof.
  intros Hw H;unfold narrow;apply narrow_loop_preserves;[intros;apply narrowing_step_sound;assumption|exact H].
Qed.

Lemma included_spec a b : included a b=true <->
  forall k, Memory.leb(PMap.find k a)(PMap.find k b)=true.
Proof.
  split.
  - intros H k;destruct(PMap.find k a) eqn:Ha;[exact(p_forall_find H Ha)|reflexivity].
  - intro H;unfold included,p_forall;apply forallb_forall;intros [k v] Hkv;cbn.
    assert(Hfind:PMap.find k a=Some v).
    { apply PMap.find_1,PMap.elements_2,InA_alt;exists(k,v);split;[split;[split;reflexivity|reflexivity]|exact Hkv]. }
    specialize(H k);now rewrite Hfind in H.
Qed.
Lemma included_refl i : included i i=true.
Proof. apply included_spec;intro k;apply state_leb_refl. Qed.
Lemma included_trans a b c : included a b=true -> included b c=true -> included a c=true.
Proof.
  rewrite !included_spec;intros Hab Hbc k;eapply state_leb_trans;[apply Hab|apply Hbc].
Qed.
Theorem narrow_reductive w c entry vars i : included (narrow w c entry vars i) i=true.
Proof.
  unfold narrow;apply narrow_loop_preserves;[|apply included_refl].
  intros a Ha;eapply included_trans;[apply narrow_invariant_reductive|exact Ha].
Qed.

Print Assumptions narrow_stabilizes.
Print Assumptions narrow_sound.
