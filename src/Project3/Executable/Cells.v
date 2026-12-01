From DAnalyzer.Project3.Executable Require Export Scalar.
From Stdlib Require Import FMapAVL FMapFacts OrderedTypeEx SetoidList.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Record cell := Cell { may_undef : bool; numbers : numeric; locations : list string }.

Definition impossible := Cell false bottom [].

Definition undefined := Cell true bottom [].

Definition integer a := Cell false a [].

Definition address x := Cell false bottom [x].

Definition defined a := Cell false (numbers a) (locations a).

Definition cell_mem a (v : option value) := match v with
| None => may_undef a=true
| Some (Int z) => contains (numbers a) z
| Some (Loc x) => In x (locations a) end.

Definition union_locations xs ys := nodup string_dec (xs++ys).

Definition cell_join a b := Cell (may_undef a || may_undef b)
  (Scalar.join (numbers a) (numbers b)) (union_locations (locations a) (locations b)).

Definition cell_widen a b := Cell (may_undef a || may_undef b)
  (Scalar.widen (numbers a) (numbers b)) (union_locations (locations a) (locations b)).

Definition string_mem x xs := if in_dec string_dec x xs then true else false.

Definition cell_leb a b :=
  implb (may_undef a) (may_undef b) && Scalar.leb (numbers a) (numbers b) &&
  forallb (fun x => string_mem x (locations b)) (locations a).

Module SMap := FMapAVL.Make(String_as_OT).

Module SF := WFacts_fun String_as_OT SMap.

Definition cells := SMap.t cell.

Definition default_cell a := match a with Some c => c | None => undefined end.

Definition get (m : cells) x := default_cell (SMap.find x m).

Definition cells_mem (a : cells) (m : memory) := forall x, cell_mem (get a x) (m x).

Definition s_forall {A} (f : string -> A -> bool) (m : SMap.t A) :=
  forallb (fun p => f (fst p) (snd p)) (SMap.elements m).

Definition join_cell_options (op : cell -> cell -> cell) (a b : option cell) := match a,b with
| None,None => None | _,_ => Some (op (default_cell a) (default_cell b)) end.

Definition cells_join a b := SMap.map2 (join_cell_options cell_join) a b.

Definition cells_widen a b := SMap.map2 (join_cell_options cell_widen) a b.

Definition cells_leb a b :=
  s_forall (fun x v => cell_leb v (get b x)) a &&
  s_forall (fun x v => cell_leb (get a x) v) b.

Definition cell_widen_with limit ts a b := Cell (may_undef a || may_undef b)
  (Scalar.widen_with limit ts (numbers a) (numbers b)) (union_locations (locations a) (locations b)).

Definition cells_widen_with limit ts a b := SMap.map2 (join_cell_options (cell_widen_with limit ts)) a b.

(* Lemmas and theorems. *)

Lemma defined_sound a v : cell_mem a (Some v) -> cell_mem (defined a) (Some v).
Proof. destruct v; trivial. Qed.

Lemma cell_join_sound a b v : cell_mem a v \/ cell_mem b v -> cell_mem (cell_join a b) v.
Proof.
  destruct v as [[z|x]|]; cbn [cell_mem cell_join union_locations].
  - apply Scalar.join_sound.
  - change (In x (locations a) \/ In x (locations b) -> In x (union_locations (locations a) (locations b))).
    unfold union_locations. rewrite nodup_In,in_app_iff. tauto.
  - apply Bool.orb_true_iff.
Qed.

Lemma cell_widen_sound a b v : cell_mem a v \/ cell_mem b v -> cell_mem (cell_widen a b) v.
Proof.
  destruct v as [[z|x]|]; cbn [cell_mem cell_widen union_locations].
  - apply Scalar.widen_sound.
  - change (In x (locations a) \/ In x (locations b) -> In x (union_locations (locations a) (locations b))).
    unfold union_locations. rewrite nodup_In,in_app_iff. tauto.
  - apply Bool.orb_true_iff.
Qed.

Lemma string_mem_spec x xs : string_mem x xs=true <-> In x xs.
Proof. unfold string_mem; destruct (in_dec string_dec x xs); intuition discriminate. Qed.

Lemma cell_leb_sound a b : cell_leb a b=true -> forall v, cell_mem a v -> cell_mem b v.
Proof.
  unfold cell_leb. rewrite !Bool.andb_true_iff.
  intros [[Hu Hn] Hp] [[z|x]|] H; cbn [cell_mem] in *.
  - eapply Scalar.leb_sound; eauto.
  - rewrite forallb_forall in Hp. apply string_mem_spec,Hp,H.
  - rewrite H in Hu. exact Hu.
Qed.

Lemma s_forall_find {A} f (m : SMap.t A) x v :
  s_forall f m=true -> SMap.find x m=Some v -> f x v=true.
Proof.
  intros H Hf. apply SMap.find_2,SMap.elements_1 in Hf.
  apply InA_alt in Hf. destruct Hf as [[k u] [He Hin]].
  change (x=k /\ v=u) in He. destruct He; subst.
  unfold s_forall in H. rewrite forallb_forall in H. exact (H (k,u) Hin).
Qed.
Arguments s_forall_find {A f m x v} _ _.

Lemma get_add_same a x v : get (SMap.add x v a) x=v.
Proof. unfold get. rewrite SF.add_eq_o by reflexivity. reflexivity. Qed.

Lemma get_add_other a x y v : y<>x -> get (SMap.add x v a) y=get a y.
Proof. intro H. unfold get. rewrite SF.add_neq_o by congruence. reflexivity. Qed.

Lemma cells_empty : cells_mem (SMap.empty cell) empty.
Proof. intro x. unfold get; rewrite SF.empty_o. reflexivity. Qed.

Lemma cells_set_sound a m x av v : cells_mem a m -> cell_mem av (Some v) ->
  cells_mem (SMap.add x av a) (update m x v).
Proof.
  intros Hm Hv y. destruct (string_dec y x) as [->|H].
  - rewrite get_add_same,update_same. exact Hv.
  - rewrite get_add_other,update_other by assumption. apply Hm.
Qed.

Lemma cells_join_sound a b m : cells_mem a m \/ cells_mem b m -> cells_mem (cells_join a b) m.
Proof.
  intros H x. unfold cells_join,get. rewrite SF.map2_1bis by reflexivity.
  destruct H as [H|H]; specialize (H x); unfold get in H;
    destruct (SMap.find x a), (SMap.find x b); cbn [join_cell_options default_cell] in *;
    auto using cell_join_sound.
Qed.

Lemma cells_widen_sound a b m : cells_mem a m \/ cells_mem b m -> cells_mem (cells_widen a b) m.
Proof.
  intros H x. unfold cells_widen,get. rewrite SF.map2_1bis by reflexivity.
  destruct H as [H|H]; specialize (H x); unfold get in H;
    destruct (SMap.find x a), (SMap.find x b); cbn [join_cell_options default_cell] in *;
    auto using cell_widen_sound.
Qed.

Lemma cells_leb_sound a b : cells_leb a b=true -> forall m, cells_mem a m -> cells_mem b m.
Proof.
  unfold cells_leb. rewrite Bool.andb_true_iff. intros [Ha Hb] m Hm x.
  specialize (Hm x). unfold get in Hm |- *.
  destruct (SMap.find x a) as [v|] eqn:Hav.
  - pose proof (s_forall_find Ha Hav) as H.
    eapply cell_leb_sound; [exact H|exact Hm].
  - destruct (SMap.find x b) as [v|] eqn:Hbv; [|exact Hm].
    pose proof (s_forall_find Hb Hbv) as H. unfold get in H. rewrite Hav in H.
    eapply cell_leb_sound; eauto.
Qed.

Lemma cell_widen_with_sound limit ts a b v : cell_mem a v \/ cell_mem b v -> cell_mem (cell_widen_with limit ts a b) v.
Proof.
  destruct v as [[z|x]|]; cbn [cell_mem cell_widen_with].
  - apply Scalar.widen_with_sound.
  - change (In x (locations a) \/ In x (locations b) -> In x (union_locations (locations a) (locations b))).
    unfold union_locations. rewrite nodup_In,in_app_iff. tauto.
  - apply Bool.orb_true_iff.
Qed.

Lemma cells_widen_with_sound limit ts a b m : cells_mem a m \/ cells_mem b m -> cells_mem (cells_widen_with limit ts a b) m.
Proof.
  intros H x. unfold cells_widen_with,get. rewrite SF.map2_1bis by reflexivity.
  destruct H as [H|H]; specialize (H x); unfold get in H;
    destruct (SMap.find x a), (SMap.find x b); cbn [join_cell_options default_cell] in *;
    auto using cell_widen_with_sound.
Qed.
