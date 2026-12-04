From DAnalyzer.Project3.Executable Require Export Cells.
From Stdlib Require Import FMapAVL FMapFacts OrderedTypeEx SetoidList.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Module PairKey := PairOrderedType String_as_OT String_as_OT.

Module RMap := FMapAVL.Make(PairKey).

Module RF := WFacts_fun PairKey RMap.

Record pair_info := PairInfo { sum_info : Scalar; diff_info : Scalar }.

Definition pair_bottom := PairInfo sbottom sbottom.
Definition pair_top := PairInfo stop stop.

Definition pair_mem d u v := smem (sum_info d) (u+v) /\ smem (diff_info d) (u-v).

Definition pair_join a b := PairInfo (sjoin (sum_info a) (sum_info b)) (sjoin (diff_info a) (diff_info b)).

Definition scalar_widen a b := vs (Scalar.widen {|vr:=RAll;vs:=a|} {|vr:=RAll;vs:=b|}).

Definition pair_widen a b := PairInfo (scalar_widen (sum_info a) (sum_info b))
  (scalar_widen (diff_info a) (diff_info b)).

Definition pair_leb a b := sleb (sum_info a) (sum_info b) && sleb (diff_info a) (diff_info b).

Definition pairs := RMap.t pair_info.

Definition get_pair (r : pairs) x y := match RMap.find (x,y) r with Some d => d | None => pair_top end.

Definition pairs_mem r (m : memory) := forall x y u v,
  m x=Some (Int u) -> m y=Some (Int v) -> pair_mem (get_pair r x y) u v.

Definition r_forall {A} (f : (string*string) -> A -> bool) (m : RMap.t A) :=
  forallb (fun p => f (fst p) (snd p)) (RMap.elements m).

Definition join_pair_options (op : pair_info -> pair_info -> pair_info) (a b : option pair_info) := match a,b with
| Some a,Some b => Some (op a b) | _,_ => None end.

Definition pairs_join a b := RMap.map2 (join_pair_options pair_join) a b.

Definition pairs_widen a b := RMap.map2 (join_pair_options pair_widen) a b.

Definition pairs_leb a b := r_forall (fun k d => pair_leb (get_pair a (fst k) (snd k)) d) b.

Record abstract_memory := AM { env : cells; relational : pairs }.

Definition represents a m := cells_mem (env a) m /\ pairs_mem (relational a) m.

Definition state := option abstract_memory.

Definition gamma (a : state) m := match a with None => False | Some a => represents a m end.

Definition join_memory a b := AM (cells_join (env a) (env b)) (pairs_join (relational a) (relational b)).

Definition widen_memory a b := AM (cells_widen (env a) (env b)) (pairs_widen (relational a) (relational b)).

Definition join (a b : state) := match a,b with
| None,_ => b | _,None => a | Some a,Some b => Some (join_memory a b) end.

Definition widen (a b : state) := match a,b with
| None,_ => b | _,None => a | Some a,Some b => Some (widen_memory a b) end.

Definition memory_leb a b := cells_leb (env a) (env b) && pairs_leb (relational a) (relational b).

Definition leb (a b : state) := match a,b with
| None,_ => true | _,None => false | Some a,Some b => memory_leb a b end.

Definition initial vars : state := Some (AM (SMap.empty cell)
  (* No pair of integer cells exists in the empty concrete memory. *)
  (fold_right (fun k r => RMap.add k pair_bottom r) (RMap.empty pair_info)
    (flat_map (fun x => map (fun y => (x,y)) vars) vars))).

Definition refine_cell a x c := AM (SMap.add x c (env a)) (relational a).

Definition cell_emptyb a := negb (may_undef a) && Scalar.emptyb (numbers a) &&
  match locations a with [] => true | _ => false end.

Definition normalize a : state :=
  if s_forall (fun _ v => negb (cell_emptyb v)) (env a) then Some a else None.

Definition scalar_widen_with ts a b := vs (Scalar.widen_with None ts {|vr:=RAll;vs:=a|} {|vr:=RAll;vs:=b|}).

Definition pair_widen_with ts a b := PairInfo (scalar_widen_with ts (sum_info a) (sum_info b))
  (scalar_widen_with ts (diff_info a) (diff_info b)).

Definition pairs_widen_with ts a b := RMap.map2 (join_pair_options (pair_widen_with ts)) a b.

Definition widen_with limit ts (a b : state) := match a,b with
| None,_ => b | _,None => a
| Some a,Some b => Some (AM (cells_widen_with limit ts (env a) (env b))
    (pairs_widen_with ts (relational a) (relational b))) end.

(* Lemmas and theorems. *)

Lemma pair_top_sound u v : pair_mem pair_top u v.
Proof. split; apply stop_sound. Qed.

Lemma pair_join_sound a b u v : pair_mem a u v \/ pair_mem b u v -> pair_mem (pair_join a b) u v.
Proof. intros [[]|[]]; split; apply sjoin_sound; auto. Qed.

Lemma scalar_widen_sound a b z : smem a z \/ smem b z -> smem (scalar_widen a b) z.
Proof.
  intro H. assert (Hn:contains {|vr:=RAll;vs:=a|} z \/ contains {|vr:=RAll;vs:=b|} z).
  { destruct H; [left|right]; split; try apply rtop_sound; assumption. }
  exact (proj2 (Scalar.widen_sound Hn)).
Qed.

Lemma pair_widen_sound a b u v : pair_mem a u v \/ pair_mem b u v -> pair_mem (pair_widen a b) u v.
Proof. intros [[]|[]]; split; apply scalar_widen_sound; auto. Qed.

Lemma pair_leb_sound a b : pair_leb a b=true -> forall u v, pair_mem a u v -> pair_mem b u v.
Proof.
  unfold pair_leb. rewrite Bool.andb_true_iff. intros [Hs Hd] u v [Hu Hv].
  split; eapply sleb_sound; eauto.
Qed.

Lemma r_forall_find {A} f (m : RMap.t A) k v :
  r_forall f m=true -> RMap.find k m=Some v -> f k v=true.
Proof.
  intros H Hf. apply RMap.find_2,RMap.elements_1 in Hf.
  apply InA_alt in Hf. destruct Hf as [[[x y] u] [He Hin]].
  destruct k as [a b]. change ((a=x /\ b=y) /\ v=u) in He.
  destruct He as [[-> ->] ->].
  unfold r_forall in H. rewrite forallb_forall in H. exact (H ((x,y),u) Hin).
Qed.
Arguments r_forall_find {A f m k v} _ _.

Lemma pairs_join_sound a b m : pairs_mem a m \/ pairs_mem b m -> pairs_mem (pairs_join a b) m.
Proof.
  intros H x y u v Hx Hy. unfold get_pair,pairs_join.
  rewrite RF.map2_1bis by reflexivity.
  destruct H as [H|H]; specialize (H x y u v Hx Hy); unfold get_pair in H;
    destruct (RMap.find (x,y) a), (RMap.find (x,y) b);
    cbn [join_pair_options]; auto using pair_join_sound,pair_top_sound.
Qed.

Lemma pairs_widen_sound a b m : pairs_mem a m \/ pairs_mem b m -> pairs_mem (pairs_widen a b) m.
Proof.
  intros H x y u v Hx Hy. unfold get_pair,pairs_widen.
  rewrite RF.map2_1bis by reflexivity.
  destruct H as [H|H]; specialize (H x y u v Hx Hy); unfold get_pair in H;
    destruct (RMap.find (x,y) a), (RMap.find (x,y) b);
    cbn [join_pair_options]; auto using pair_widen_sound,pair_top_sound.
Qed.

Lemma pairs_leb_sound a b : pairs_leb a b=true -> forall m, pairs_mem a m -> pairs_mem b m.
Proof.
  intros H m Hm x y u v Hx Hy. unfold get_pair.
  destruct (RMap.find (x,y) b) as [d|] eqn:Hd; [|apply pair_top_sound].
  pose proof (r_forall_find H Hd) as Hle. cbn in Hle.
  eapply pair_leb_sound; [exact Hle|apply Hm;assumption].
Qed.

Lemma join_sound a b m : gamma a m \/ gamma b m -> gamma (join a b) m.
Proof.
  destruct a as [a|],b as [b|]; cbn [gamma join]; try tauto.
  intros [[Ha Hr]|[Ha Hr]]; split;
    [apply cells_join_sound|apply pairs_join_sound|apply cells_join_sound|apply pairs_join_sound]; auto.
Qed.

Lemma widen_sound a b m : gamma a m \/ gamma b m -> gamma (widen a b) m.
Proof.
  destruct a as [a|],b as [b|]; cbn [gamma widen]; try tauto.
  intros [[Ha Hr]|[Ha Hr]]; split;
    [apply cells_widen_sound|apply pairs_widen_sound|apply cells_widen_sound|apply pairs_widen_sound]; auto.
Qed.

Lemma leb_sound a b : leb a b=true -> forall m, gamma a m -> gamma b m.
Proof.
  destruct a as [a|],b as [b|]; cbn [leb gamma]; try discriminate; try tauto.
  unfold memory_leb. rewrite Bool.andb_true_iff. intros [Hc Hr] m [Hm Hrel].
  split; [eapply cells_leb_sound|eapply pairs_leb_sound]; eauto.
Qed.

Lemma initial_sound vars : gamma (initial vars) empty.
Proof. split; [apply cells_empty|]. intros x y u v H. discriminate. Qed.

Lemma refine_cell_sound a m x c : represents a m -> cell_mem c (m x) -> represents (refine_cell a x c) m.
Proof.
  intros [Hc Hr] H. split; [|exact Hr]. intro y.
  change (cell_mem (get (SMap.add x c (env a)) y) (m y)).
  destruct (string_dec y x) as [->|Hne]; [rewrite get_add_same;exact H|].
  rewrite get_add_other by assumption. apply Hc.
Qed.

Lemma cell_emptyb_sound a v : cell_emptyb a=true -> ~cell_mem a v.
Proof.
  unfold cell_emptyb. rewrite !Bool.andb_true_iff. intros [[Hu Hn] Hl] H.
  destruct v as [[z|x]|]; cbn [cell_mem] in H.
  - eapply Scalar.emptyb_sound; eauto.
  - destruct (locations a); [contradiction|discriminate].
  - rewrite H in Hu; discriminate.
Qed.

Lemma s_elements_find {A} (m : SMap.t A) x v :
  In (x,v) (SMap.elements m) -> SMap.find x m=Some v.
Proof.
  intro H. apply SMap.find_1,SMap.elements_2. apply InA_alt.
  exists (x,v). split; [split;reflexivity|exact H].
Qed.
Arguments s_elements_find {A m x v} _.

Lemma normalize_sound a m : represents a m -> gamma (normalize a) m.
Proof.
  intro H. assert (Hvalid:s_forall (fun _ v => negb (cell_emptyb v)) (env a)=true).
  { unfold s_forall. rewrite forallb_forall. intros [x v] Hin; cbn.
    destruct (cell_emptyb v) eqn:Hv; [|reflexivity].
    exfalso. apply (cell_emptyb_sound v (m x) Hv).
    pose proof (proj1 H x) as Hx. unfold get in Hx.
    rewrite (s_elements_find Hin) in Hx. exact Hx. }
  unfold normalize. rewrite Hvalid. exact H.
Qed.

Lemma scalar_widen_with_sound ts a b z : smem a z \/ smem b z -> smem (scalar_widen_with ts a b) z.
Proof.
  intro H. assert (Hn:contains {|vr:=RAll;vs:=a|} z \/ contains {|vr:=RAll;vs:=b|} z).
  { destruct H; [left|right]; split; try apply rtop_sound; assumption. }
  exact (proj2 (Scalar.widen_with_sound None ts Hn)).
Qed.

Lemma pair_widen_with_sound ts a b u v : pair_mem a u v \/ pair_mem b u v -> pair_mem (pair_widen_with ts a b) u v.
Proof. intros [[]|[]]; split; apply scalar_widen_with_sound; auto. Qed.

Lemma pairs_widen_with_sound ts a b m : pairs_mem a m \/ pairs_mem b m -> pairs_mem (pairs_widen_with ts a b) m.
Proof.
  intros H x y u v Hx Hy. unfold get_pair,pairs_widen_with.
  rewrite RF.map2_1bis by reflexivity.
  destruct H as [H|H]; specialize (H x y u v Hx Hy); unfold get_pair in H;
    destruct (RMap.find (x,y) a), (RMap.find (x,y) b);
    cbn [join_pair_options]; auto using pair_widen_with_sound,pair_top_sound.
Qed.

Lemma widen_with_sound limit ts a b m : gamma a m \/ gamma b m -> gamma (widen_with limit ts a b) m.
Proof.
  destruct a as [a|],b as [b|]; cbn [gamma widen_with]; try tauto.
  intros [[Ha Hr]|[Ha Hr]]; split;
    [apply cells_widen_with_sound|apply pairs_widen_with_sound|apply cells_widen_with_sound|apply pairs_widen_with_sound]; auto.
Qed.
