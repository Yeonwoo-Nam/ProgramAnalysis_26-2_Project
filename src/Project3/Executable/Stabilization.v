From DAnalyzer.Project3.Executable Require Export Check.
From Stdlib Require Import NArith Nnat Wellfounded Lexicographic_Product Relation_Operators.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

(* Definitions. *)

(* A finite lexicographic ordinal. The coordinates are binary at runtime;
   well-foundedness proofs, including their natural measures, are erased. *)
Definition rank := (N * (N * (N * N)))%type.
Definition zero_rank : rank := (0,(0,(0,0))).
Definition rank_add (a b : rank) : rank :=
  (fst a + fst b,(fst(snd a)+fst(snd b),
    (fst(snd(snd a))+fst(snd(snd b)),snd(snd(snd a))+snd(snd(snd b))))).
Definition rank_lt := slexprod N (N*(N*N)) N.lt
  (slexprod N (N*N) N.lt (slexprod N N N.lt N.lt)).
Definition rank_le (a b : rank) := rank_lt a b \/ a=b.
Definition rank_ltb (a b : rank) :=
  orb (fst a <? fst b) (andb (fst a =? fst b)
  (orb (fst(snd a) <? fst(snd b)) (andb (fst(snd a) =? fst(snd b))
  (orb (fst(snd(snd a)) <? fst(snd(snd b)))
   (andb (fst(snd(snd a)) =? fst(snd(snd b)))
    (snd(snd(snd a)) <? snd(snd(snd b)))))))).
Definition rank_zerob (a : rank) :=
  (fst a =? 0) && (fst(snd a) =? 0) &&
  (fst(snd(snd a)) =? 0) && (snd(snd(snd a)) =? 0).
Definition rank_sum {A} (f : A -> rank) xs :=
  fold_right (fun x r => rank_add (f x) r) zero_rank xs.

Definition interval_phase i : N := match i with IEmpty => 1 | _ => 0 end.
Definition congruence_phase c : N := match c with
| CEmpty => 2 | Cong d _ => if Z.eqb d 0 then 1 else 0 end.
Definition interval_weight ts i : N := match i with
| IEmpty => 0
| IRange l u =>
    (match l with None => 0 | Some z => 1+N.of_nat(length(List.filter (fun t => Z.ltb t z) ts)) end) +
    (match u with None => 0 | Some z => 1+N.of_nat(length(List.filter (fun t => Z.ltb z t) ts)) end)
end.
Definition congruence_weight c : N := match c with
| CEmpty => 0 | Cong d _ => Z.to_N (Z.abs d-1) end.
Definition residue_weight modulus r : N := match r with
| RS.RAll => 0
| RS.RSet xs => 1 + (Z.to_N modulus - N.of_nat(length(nodup Z.eq_dec xs))) end.
Definition scalar_rank ts s : rank :=
  (0,(0,(interval_phase(fi s)+congruence_phase(fc s),
    interval_weight ts (fi s)+congruence_weight(fc s)))).
Definition numeric_rank ts a : rank :=
  rank_add (scalar_rank ts (vs a))
    (0,(0,(0,residue_weight modulus_left (rleft(vr a))+
      residue_weight modulus_right (rright(vr a))))).
Definition cell_rank ts vars c : rank :=
  rank_add (numeric_rank ts (numbers c))
    (0,(0,(0,(if may_undef c then 0 else 1)+
      N.of_nat(length(List.filter (fun x => negb(string_mem x (locations c))) vars))))).
Definition pair_rank ts d := rank_add (scalar_rank ts (sum_info d)) (scalar_rank ts (diff_info d)).
Definition memory_rank ts vars (a : state) : rank := match a with
| None => (0,(1,(0,0)))
| Some m => rank_add
    (rank_sum (fun x => cell_rank ts vars (get (env m) x)) vars)
    (rank_sum (fun x => rank_sum (fun y => pair_rank ts (get_pair (relational m) x y)) vars) vars)
end.

Definition top_cell vars := Cell true vtop vars.
Definition top_memory vars : state := Some (AM
  (fold_right (fun x m => SMap.add x (top_cell vars) m) (SMap.empty cell) vars)
  (RMap.empty pair_info)).

Definition scoped_memory vars (m : memory) := forall x v, m x=Some v ->
  In x vars /\ match v with Int _ => True | Loc y => In y vars end.

(* Lemmas and theorems. *)

Lemma rank_lt_wf : well_founded rank_lt.
Proof. repeat apply wf_slexprod; apply N.lt_wf_0. Qed.

Lemma slexprod_spec {A B} (R : A -> A -> Prop) (S : B -> B -> Prop) a b c d :
  slexprod A B R S (a,b) (c,d) <-> R a c \/ a=c /\ S b d.
Proof.
  split;[intro H;inversion H;subst;auto|intros [H|[-> H]];[apply left_slex|apply right_slex];assumption].
Qed.

Lemma rank_lt_spec a b : rank_lt a b <->
  fst a < fst b \/ fst a=fst b /\
  (fst(snd a)<fst(snd b) \/ fst(snd a)=fst(snd b) /\
  (fst(snd(snd a))<fst(snd(snd b)) \/
   fst(snd(snd a))=fst(snd(snd b)) /\ snd(snd(snd a))<snd(snd(snd b)))).
Proof.
  destruct a as [a1 [a2 [a3 a4]]],b as [b1 [b2 [b3 b4]]].
  unfold rank_lt. rewrite !slexprod_spec. reflexivity.
Qed.

Lemma rank_ltb_spec a b : rank_ltb a b=true <-> rank_lt a b.
Proof.
  unfold rank_ltb. rewrite rank_lt_spec.
  repeat first [rewrite Bool.orb_true_iff | rewrite Bool.andb_true_iff].
  repeat rewrite N.ltb_lt. repeat rewrite N.eqb_eq. tauto.
Qed.

Lemma rank_zero_spec a : rank_zerob a=true <-> a=zero_rank.
Proof.
  destruct a as [a [b [c d]]]. unfold rank_zerob,zero_rank;cbn.
  repeat rewrite Bool.andb_true_iff. repeat rewrite N.eqb_eq.
  split;[intros [[[-> ->] ->] ->];reflexivity|intro H;inversion H;auto].
Qed.

Lemma rank_nonzero a : rank_zerob a=false -> rank_lt zero_rank a.
Proof.
  destruct a as [a [b [c d]]]. unfold rank_zerob,zero_rank;cbn.
  intro H. apply rank_lt_spec;cbn.
  repeat match goal with
  | |- ?a < ?b \/ _ => destruct (N.eq_dec a b);[right;split;[assumption|]|left;lia]
  end. destruct (N.eq_dec d 0);[subst;discriminate|lia].
Qed.

Lemma rank_lt_trans a b c : rank_lt a b -> rank_lt b c -> rank_lt a c.
Proof. rewrite !rank_lt_spec. intuition lia. Qed.

Lemma rank_lt_irrefl a : ~rank_lt a a.
Proof. rewrite rank_lt_spec. intuition lia. Qed.

Lemma rank_le_trans a b c : rank_le a b -> rank_le b c -> rank_le a c.
Proof. intros [H| ->] [G| ->];unfold rank_le;eauto using rank_lt_trans. Qed.

Lemma rank_add_lt a b c d : rank_lt a b -> rank_le c d ->
  rank_lt (rank_add a c) (rank_add b d).
Proof.
  destruct a as [a1 [a2 [a3 a4]]],b as [b1 [b2 [b3 b4]]],c as [c1 [c2 [c3 c4]]],d as [d1 [d2 [d3 d4]]].
  unfold rank_le. rewrite !rank_lt_spec. cbn [rank_add fst snd]. intros H [G|G];[intuition lia|inversion G;subst;intuition lia].
Qed.

Lemma rank_add_comm a b : rank_add a b=rank_add b a.
Proof. destruct a as [a1 [a2 [a3 a4]]],b as [b1 [b2 [b3 b4]]];unfold rank_add;cbn;f_equal;[lia|];f_equal;[lia|];f_equal;lia. Qed.

Lemma rank_add_le a b c d : rank_le a b -> rank_le c d ->
  rank_le (rank_add a c) (rank_add b d).
Proof.
  intros [H| ->] G;[left;apply rank_add_lt;assumption|].
  destruct G as [G| ->];[left;rewrite (rank_add_comm b c),(rank_add_comm b d);apply rank_add_lt;[assumption|right;reflexivity]|right;reflexivity].
Qed.

Lemma rank_add_lt_r a b c d : rank_le a b -> rank_lt c d ->
  rank_lt (rank_add a c) (rank_add b d).
Proof. intros H G. rewrite (rank_add_comm a c),(rank_add_comm b d). apply rank_add_lt;assumption. Qed.

Lemma rank_sum_le {A} xs (f g : A -> rank) :
  (forall x, In x xs -> rank_le (g x) (f x)) ->
  rank_le (rank_sum g xs) (rank_sum f xs).
Proof.
  induction xs as [|x xs IH];cbn [rank_sum fold_right];intro H;[right;reflexivity|].
  apply rank_add_le;[apply H;left;reflexivity|apply IH;intros;apply H;right;assumption].
Qed.

Lemma rank_sum_lt {A} (eq_dec : forall a b : A, {a=b}+{a<>b}) xs (f g : A -> rank) p :
  In p xs -> rank_lt (g p) (f p) ->
  (forall q, q<>p -> g q=f q) -> rank_lt (rank_sum g xs) (rank_sum f xs).
Proof.
  intros Hin Hlt Heq. induction xs as [|x xs IH];[contradiction|].
  cbn [rank_sum fold_right]. destruct (eq_dec x p) as [->|Hne].
  - apply rank_add_lt;[assumption|apply rank_sum_le;intros q _;destruct (eq_dec q p) as [->|H];[left;assumption|right;apply Heq;assumption]].
  - rewrite (Heq x Hne). apply rank_add_lt_r;[right;reflexivity|].
    apply IH. destruct Hin as [H|H];[congruence|assumption].
Qed.

Lemma top_cell_lookup vars x : In x vars ->
  get (fold_right (fun x m => SMap.add x (top_cell vars) m) (SMap.empty cell) vars) x=top_cell vars.
Proof.
  assert (H:forall xs, In x xs ->
    get (fold_right (fun y m => SMap.add y (top_cell vars) m) (SMap.empty cell) xs) x=top_cell vars).
  { induction xs as [|y ys IH];cbn [In fold_right];[tauto|].
    intros [Heq|Hin].
    - subst y. unfold get. rewrite SF.add_eq_o by reflexivity. reflexivity.
    - unfold get in *. rewrite SF.add_o. destruct (SMap.E.eq_dec y x);auto. }
  apply H.
Qed.

Lemma rank_add_zero : rank_add zero_rank zero_rank=zero_rank.
Proof. reflexivity. Qed.

Lemma rank_sum_zero {A} xs (f : A -> rank) :
  (forall x, In x xs -> f x=zero_rank) -> rank_sum f xs=zero_rank.
Proof.
  induction xs as [|x xs IH];cbn [rank_sum fold_right];intro H;[reflexivity|].
  change (rank_add (f x) (rank_sum f xs)=zero_rank).
  rewrite (H x (or_introl eq_refl)),IH;[reflexivity|intros;apply H;right;assumption].
Qed.

Lemma memory_rank_top ts vars : memory_rank ts vars (top_memory vars)=zero_rank.
Proof.
  unfold memory_rank,top_memory. cbn [env relational].
  rewrite !rank_sum_zero;try reflexivity.
  - intros x Hx. apply rank_sum_zero. intros y Hy. unfold get_pair.
    rewrite RF.empty_o. reflexivity.
  - intros x Hx. rewrite top_cell_lookup by assumption.
    unfold cell_rank,top_cell,numeric_rank,scalar_rank,interval_phase,congruence_phase,
      interval_weight,congruence_weight,residue_weight,vtop,stop,itop,ctop,RAll.
    cbn [numbers may_undef locations vr vs fi fc rleft rright].
    assert (Hfilter:List.filter (fun x => negb(string_mem x vars)) vars=[]).
    { transitivity (List.filter (fun _ : string => false) vars);[|apply filter_false].
      apply filter_ext_in. intros y Hy. unfold string_mem.
      destruct (in_dec string_dec y vars);[reflexivity|contradiction]. }
    rewrite Hfilter. reflexivity.
Qed.

Lemma top_memory_sound vars m : scoped_memory vars m -> gamma (top_memory vars) m.
Proof.
  intro Hscope. split.
  - intro x. unfold top_memory;cbn [env].
    destruct (m x) as [[z|y]|] eqn:Hx.
    + destruct (Hscope x (Int z) Hx) as [Hin _].
      rewrite top_cell_lookup by assumption. apply vtop_sound.
    + destruct (Hscope x (Loc y) Hx) as [Hin Hy].
      rewrite top_cell_lookup by assumption. exact Hy.
    + assert (Hu:forall xs, may_undef (get
        (fold_right (fun y m => SMap.add y (top_cell vars) m) (SMap.empty cell) xs) x)=true).
      { induction xs as [|y ys IH];unfold get in *;cbn [fold_right].
        - rewrite SF.empty_o. reflexivity.
        - rewrite SF.add_o. destruct (SMap.E.eq_dec y x);[reflexivity|exact IH]. }
      apply Hu.
  - intros x y u v Hx Hy. unfold top_memory;cbn [relational].
    unfold get_pair. rewrite RF.empty_o. apply pair_top_sound.
Qed.

