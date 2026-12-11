From DAnalyzer.Project3.Executable Require Export Narrowing.
From Stdlib Require Import SetoidList Program.Wf Wellfounded Lexicographic_Product Relation_Operators.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Align maps once when checking whether a local narrowing changes anything.
   A stable point retains its original memory and all shared descriptors. *)
Definition cell_narrow_mark (old fresh : option cell) := match old with
| None => None
| Some a => Some (cell_leb a (narrow_cell a (default_cell fresh))) end.
Definition pair_narrow_mark (old fresh : option pair_info) := match old with
| None => None
| Some a => Some (pair_leb a (narrow_pair a (match fresh with Some b => b | None => pair_top end))) end.
Definition narrow_unchanged_memory old fresh :=
  s_forall (fun _ b => b) (SMap.map2 cell_narrow_mark (env old) (env fresh)) &&
  r_forall (fun _ b => b) (RMap.map2 pair_narrow_mark (relational old) (relational fresh)).
Definition narrow_unchanged (old fresh : state) := match old,fresh with
| None,_ => true | Some _,None => false
| Some a,Some b => narrow_unchanged_memory a b end.

Lemma cell_narrow_mark_find old fresh x :
  SMap.find x (SMap.map2 cell_narrow_mark old fresh)=
  cell_narrow_mark (SMap.find x old) (SMap.find x fresh).
Proof. apply SF.map2_1bis;reflexivity. Qed.
Lemma pair_narrow_mark_find old fresh x y :
  RMap.find (x,y) (RMap.map2 pair_narrow_mark old fresh)=
  pair_narrow_mark (RMap.find (x,y) old) (RMap.find (x,y) fresh).
Proof. apply RF.map2_1bis;reflexivity. Qed.

Lemma narrow_unchanged_memory_spec old fresh :
  narrow_unchanged_memory old fresh=true <-> memory_leb old (narrow_memory old fresh)=true.
Proof.
  unfold narrow_unchanged_memory;rewrite Bool.andb_true_iff,memory_leb_spec;split.
  - intros [Hc Hp];split.
    + intro x;unfold get;rewrite narrow_cell_find.
      destruct(SMap.find x (env old)) as [a|] eqn:Hx;[|apply cell_leb_refl].
      pose proof(@s_forall_find _ (fun _ b => b) _ x
        (cell_leb a (narrow_cell a (get(env fresh)x))) Hc) as H.
      apply H;rewrite cell_narrow_mark_find,Hx;reflexivity.
    + intros x y;unfold get_pair at 1 2;rewrite narrow_pair_find.
      destruct(RMap.find(x,y)(relational old)) as [a|] eqn:Hxy;[|apply pair_leb_refl].
      pose proof(@r_forall_find _ (fun _ b => b) _ (x,y)
        (pair_leb a (narrow_pair a (get_pair(relational fresh)x y))) Hp) as H.
      apply H;rewrite pair_narrow_mark_find,Hxy;reflexivity.
  - intros [Hc Hp];split.
    + unfold s_forall;apply forallb_forall;intros [x b] Hb;cbn.
      assert(Hx:SMap.find x (SMap.map2 cell_narrow_mark (env old)(env fresh))=Some b).
      { apply SMap.find_1,SMap.elements_2,InA_alt;exists(x,b);split;[split;reflexivity|exact Hb]. }
      rewrite cell_narrow_mark_find in Hx.
      specialize(Hc x);unfold get in Hc;rewrite narrow_cell_find in Hc.
      destruct(SMap.find x (env old));[|discriminate];inversion Hx;subst;exact Hc.
    + unfold r_forall;apply forallb_forall;intros [[x y] b] Hb;cbn.
      assert(Hxy:RMap.find(x,y)(RMap.map2 pair_narrow_mark (relational old)(relational fresh))=Some b).
      { apply RMap.find_1,RMap.elements_2,InA_alt;exists((x,y),b);split;[split;[split;reflexivity|reflexivity]|exact Hb]. }
      rewrite pair_narrow_mark_find in Hxy.
      specialize(Hp x y);unfold get_pair in Hp;rewrite narrow_pair_find in Hp.
      destruct(RMap.find(x,y)(relational old));[|discriminate];inversion Hxy;subst;exact Hp.
Qed.

Definition key_eq_dec (a b : Z*Z) : {a=b}+{a<>b}.
Proof. decide equality;apply Z.eq_dec. Defined.
Definition point_destinations c p := match fetch p c with
| None => [] | Some(IJump e) => jump_destinations c e | Some i => instruction_targets i end.
Definition dependency_graph c := map (fun p => (p,map point_key (point_destinations c p))) (points c).
Definition dependent_keys (g : list(point*list(Z*Z))) k :=
  flat_map (fun row => if key_eq_dec (point_key(fst row)) k then snd row else []) g.
Definition target_join k (a : state) (contribution : point*state) :=
  if key_eq_dec (point_key(fst contribution)) k then Memory.join a (snd contribution) else a.
Definition source_contribution w c p k a acc := match fetch p c with
| None => acc
| Some(ISet x e q) => if key_eq_dec(point_key q)k then Memory.join acc (assign w a x e) else acc
| Some(IWrite x e q) => if key_eq_dec(point_key q)k then Memory.join acc (store w a x e) else acc
| Some(INop q) => if key_eq_dec(point_key q)k then Memory.join acc a else acc
| Some(ITest e yes no) =>
    let next:=if key_eq_dec(point_key yes)k then Memory.join acc (Backward.filter w e true a) else acc in
    if key_eq_dec(point_key no)k then Memory.join next (Backward.filter w e false a) else next
| Some(IJump e) => fold_left (fun acc edge =>
    if key_eq_dec (point_key (fst edge)) k
    then Memory.join acc (jump_edge_state w e edge a) else acc)
    (jump_edges c e) acc
end.
Definition source_incoming w c k i a (row : point*list(Z*Z)) :=
  if in_dec key_eq_dec k (snd row) then
    source_contribution w c (fst row) k (lookup_state i (fst row)) a
  else a.
Definition incoming_at w c entry vars g k i :=
  fold_left (source_incoming w c k i) g
    (if key_eq_dec (point_key entry) k then initial vars else None).

Lemma key_eq_components (k l : Z*Z) : (fst k=fst l /\ snd k=snd l) <-> k=l.
Proof. destruct k,l;cbn;intuition congruence. Qed.
Lemma find_put_raw i k p a :
  PMap.find k (put i p a)=if key_eq_dec (point_key p) k then a else PMap.find k i.
Proof.
  unfold put;destruct(key_eq_dec (point_key p) k) as [<-|Hne];destruct a.
  - apply PF.add_eq_o;split;reflexivity.
  - apply PF.remove_eq_o;split;reflexivity.
  - apply PF.add_neq_o;rewrite key_eq_components;congruence.
  - apply PF.remove_neq_o;rewrite key_eq_components;congruence.
Qed.
Lemma fold_target_projection k xs i :
  PMap.find k (fold_left add_incoming xs i)=fold_left (target_join k) xs (PMap.find k i).
Proof.
  revert i;induction xs as [|[p a] xs IH];intro i;[reflexivity|].
  cbn [fold_left];rewrite IH;f_equal;unfold add_incoming,target_join;cbn [fst snd].
  rewrite find_put_raw;destruct(key_eq_dec (point_key p) k);[subst;reflexivity|reflexivity].
Qed.

Lemma successors_destination w c p a q b : In(q,b)(successors w c p a) -> In q (point_destinations c p).
Proof.
  unfold successors,point_destinations;destruct(fetch p c) as [i|];[|contradiction].
  destruct i;cbn [instruction_targets];intro H.
  - destruct H as [H|H];[inversion H;subst;cbn;tauto|contradiction].
  - destruct H as [H|H];[inversion H;subst;cbn;tauto|contradiction].
  - destruct H as [H|H];[inversion H;subst;cbn;tauto|contradiction].
  - destruct H as [H|[H|H]];try contradiction;inversion H;subst;cbn;tauto.
  - apply in_map_iff in H as [edge [Heq Hin]]. inversion Heq; subst.
    unfold jump_destinations. now apply in_map.
Qed.
Lemma target_join_absent w c p a k acc : ~In k (map point_key (point_destinations c p)) ->
  fold_left (target_join k) (successors w c p a) acc=acc.
Proof.
  intro Hnot;assert(Hall:forall q b, In(q,b)(successors w c p a) -> point_key q<>k).
  { intros q b Hin E;apply Hnot;rewrite <-E;apply in_map,(@successors_destination w c p a q b Hin). }
  remember (successors w c p a) as xs in Hall|-*;clear Heqxs.
  revert acc Hall;induction xs as [|[q b] xs IH];intros acc Hall;[reflexivity|].
  cbn [fold_left];unfold target_join at 2;cbn [fst snd];destruct(key_eq_dec (point_key q) k) as [E|Hne].
  - exfalso;apply(Hall q b (or_introl eq_refl)),E.
  - apply IH;intros r d Hd;apply(Hall r d);right;exact Hd.
Qed.
Lemma fold_left_flat_map {A B C} (f : C->B->C) (g : A->list B) xs acc :
  fold_left f (flat_map g xs) acc=fold_left (fun a x => fold_left f (g x) a) xs acc.
Proof. revert acc;induction xs as [|x xs IH];intro acc;[reflexivity|cbn [flat_map fold_left];rewrite fold_left_app;apply IH]. Qed.
Lemma fold_left_map {A B C} (f : C->B->C) (g : A->B) xs acc :
  fold_left f (map g xs) acc=fold_left (fun a x => f a (g x)) xs acc.
Proof. revert acc;induction xs as [|x xs IH];intro acc;[reflexivity|cbn [map fold_left];apply IH]. Qed.
Lemma source_contribution_exact w c p k a acc : source_contribution w c p k a acc=
  fold_left (target_join k) (successors w c p a) acc.
Proof.
  unfold source_contribution,successors;destruct(fetch p c) as [instruction|];[|reflexivity].
  destruct instruction;try reflexivity;rewrite fold_left_map;reflexivity.
Qed.
Lemma incoming_at_exact w c entry vars k i :
  incoming_at w c entry vars (dependency_graph c) k i=PMap.find k (incoming w c entry vars i).
Proof.
  unfold incoming_at,incoming;rewrite fold_target_projection,fold_left_flat_map.
  rewrite find_put_raw,PF.empty_o.
  unfold dependency_graph;rewrite fold_left_map.
  assert(Hfold:forall ps acc,
    fold_left (fun a p => source_incoming w c k i a (p,map point_key(point_destinations c p))) ps acc=
    fold_left (fun a p => fold_left (target_join k) (successors w c p (lookup_state i p)) a) ps acc).
  { intro ps;induction ps as [|p ps IH];intro acc;[reflexivity|].
    cbn [fold_left];unfold source_incoming at 2;cbn [fst snd].
    destruct(in_dec key_eq_dec k (map point_key(point_destinations c p))) as [Hin|Hnot].
    - rewrite source_contribution_exact;apply IH.
    - rewrite target_join_absent by exact Hnot;apply IH. }
  apply Hfold.
Qed.
Lemma narrow_unchanged_spec old fresh :
  narrow_unchanged old fresh=Memory.leb old (narrow_state old fresh).
Proof.
  destruct old,fresh;try reflexivity;cbn [narrow_unchanged narrow_state Memory.leb].
  apply Bool.eq_true_iff_eq,narrow_unchanged_memory_spec.
Qed.

Definition put_key (i : invariant) k (a : state) := match a with
| Some a => PMap.add k a i | None => PMap.remove k i end.
Definition update_point i k fresh := put_key i k (narrow_state (PMap.find k i) fresh).
Fixpoint queue_keys xs todo := match xs with
| [] => todo
| k::ks => queue_keys ks (if in_dec key_eq_dec k todo then todo else k::todo)
end.
Record narrowing_work := NarrowingWork { narrowed : invariant; narrow_waiting : list(Z*Z) }.
Definition narrowing_process w c entry vars g k todo i :=
  let fresh:=incoming_at w c entry vars g k i in
  if narrow_unchanged (PMap.find k i) fresh then NarrowingWork i todo else
    NarrowingWork (update_point i k fresh) (queue_keys (dependent_keys g k) todo).
Definition locally_stable w c entry vars g k i :=
  narrow_unchanged (PMap.find k i) (incoming_at w c entry vars g k i)=true.
Definition narrowing_settled w c entry vars g s :=
  forall k, ~In k (narrow_waiting s) -> locally_stable w c entry vars g k (narrowed s).

Lemma find_put_key i k a q : PMap.find q (put_key i k a)=
  if key_eq_dec k q then a else PMap.find q i.
Proof.
  unfold put_key;destruct(key_eq_dec k q) as [<-|Hne];destruct a.
  - apply PF.add_eq_o;split;reflexivity.
  - apply PF.remove_eq_o;split;reflexivity.
  - apply PF.add_neq_o;rewrite key_eq_components;congruence.
  - apply PF.remove_neq_o;rewrite key_eq_components;congruence.
Qed.
Lemma find_update_point i k fresh q : PMap.find q (update_point i k fresh)=
  if key_eq_dec k q then narrow_state (PMap.find k i) fresh else PMap.find q i.
Proof. apply find_put_key. Qed.
Lemma dependent_keys_spec g k q : In q (dependent_keys g k) <->
  exists p ts, In(p,ts)g /\ point_key p=k /\ In q ts.
Proof.
  unfold dependent_keys;rewrite in_flat_map;split.
  - intros [[p ts] [Hin Hq]];cbn [fst snd] in Hq.
    destruct(key_eq_dec (point_key p) k);[eauto|contradiction].
  - intros [p [ts [Hin [E Hq]]]];exists(p,ts);split;[exact Hin|].
    cbn [fst snd];destruct(key_eq_dec (point_key p) k);[exact Hq|contradiction].
Qed.
Lemma incoming_at_frame w c entry vars g k q fresh i : ~In q (dependent_keys g k) ->
  incoming_at w c entry vars g q (update_point i k fresh)=incoming_at w c entry vars g q i.
Proof.
  intro Hnot;unfold incoming_at.
  assert(Hrows:forall p ts, In(p,ts)g -> In q ts -> point_key p<>k).
  { intros p ts Hin Hq E;apply Hnot,dependent_keys_spec;exists p,ts;auto. }
  clear Hnot.
  generalize (if key_eq_dec (point_key entry) q then initial vars else None) as acc.
  intro acc;revert acc Hrows;induction g as [|[p ts] g IH];intros acc Hrows;[reflexivity|].
  cbn [fold_left];assert(E:source_incoming w c q (update_point i k fresh) acc (p,ts)=source_incoming w c q i acc (p,ts)).
  { unfold source_incoming;cbn [fst snd];destruct(in_dec key_eq_dec q ts) as [Hq|Hq];[|reflexivity].
    unfold lookup_state;rewrite find_update_point;destruct(key_eq_dec k (point_key p)) as [He|He];[|reflexivity].
    exfalso;apply(Hrows p ts (or_introl eq_refl) Hq);symmetry;exact He. }
  rewrite E;apply IH;intros r us Hin;apply Hrows;right;exact Hin.
Qed.
Lemma update_point_support keys vars i k fresh : narrowing_support keys vars i ->
  narrowing_support keys vars (update_point i k fresh).
Proof.
  intros H q a Hq;rewrite find_update_point in Hq.
  destruct(key_eq_dec k q) as [->|Hne];[|apply H with(a:=a);exact Hq].
  destruct(PMap.find q i) as [old|] eqn:Ho,fresh as [f|];try discriminate.
  inversion Hq;subst;destruct(H q old Ho) as [Hin Hs];split;[exact Hin|apply narrow_memory_support,Hs].
Qed.
Lemma update_point_progress keys vars i k fresh : narrowing_support keys vars i ->
  narrow_unchanged (PMap.find k i) fresh=false ->
  (narrowing_potential keys vars (update_point i k fresh)<narrowing_potential keys vars i)%nat.
Proof.
  intros Hs Hnot;rewrite narrow_unchanged_spec in Hnot.
  assert(Hold:exists a, PMap.find k i=Some a).
  { destruct(PMap.find k i);[eauto|discriminate]. }
  destruct Hold as [a Ha];destruct(Hs k a Ha) as [Hkey Hmem].
  assert(Hpoint:=@narrow_state_progress vars (PMap.find k i) fresh).
  specialize(Hpoint ltac:(rewrite Ha;exact Hmem));destruct Hpoint as [Hle Heq].
  assert(Hall:forall q, (state_potential vars (PMap.find q (update_point i k fresh))<=state_potential vars(PMap.find q i))%nat).
  { intro q;rewrite find_update_point;destruct(key_eq_dec k q) as [<-|Hne];[exact Hle|lia]. }
  destruct(@sum_nat_progress _ keys _ _ (fun q Hq => Hall q)) as [Hsum Esum].
  destruct(Nat.eq_dec (narrowing_potential keys vars (update_point i k fresh))
    (narrowing_potential keys vars i)) as [E|E];unfold narrowing_potential in *;[|lia].
  specialize(Esum E k Hkey);rewrite find_update_point in Esum.
  destruct(key_eq_dec k k);[specialize(Heq Esum);congruence|contradiction].
Qed.
Lemma update_point_reductive i k fresh : included (update_point i k fresh) i=true.
Proof.
  apply included_spec;intro q;rewrite find_update_point;destruct(key_eq_dec k q) as [<-|Hne];
    [apply narrow_state_reductive|apply state_leb_refl].
Qed.
Lemma update_point_sound w c entry vars i k : 0<=w -> covers_reachable w c entry i ->
  covers_reachable w c entry (update_point i k (incoming_at w c entry vars (dependency_graph c) k i)).
Proof.
  intros Hw Hcover p m Hr;unfold lookup_state;rewrite find_update_point.
  destruct(key_eq_dec k (point_key p)) as [->|Hne];[|apply Hcover,Hr].
  rewrite incoming_at_exact.
  pose proof(@incoming_sound w c entry vars i Hw Hcover p m Hr) as Hfresh.
  pose proof(Hcover p m Hr) as Hold.
  unfold lookup_state in Hold,Hfresh;destruct(PMap.find(point_key p)i),
    (PMap.find(point_key p)(incoming w c entry vars i));cbn [gamma narrow_state] in *;try contradiction.
  eapply narrow_memory_sound;eassumption.
Qed.
Lemma queue_keys_spec xs todo k : In k (queue_keys xs todo) <-> In k todo \/ In k xs.
Proof.
  revert todo. induction xs as [|q qs IH]; intro todo; cbn [queue_keys In]; [tauto|].
  rewrite IH. destruct (in_dec key_eq_dec q todo); cbn [In]; intuition congruence.
Qed.
Lemma narrow_residue_set_idempotent modulus old fresh :
  RS.rleb (narrow_residue_set modulus old fresh)
    (narrow_residue_set modulus (narrow_residue_set modulus old fresh) fresh)=true.
Proof.
  destruct old as [|xs],fresh as [|ys];cbn [narrow_residue_set];try apply rs_leb_refl.
  - apply rs_leb_spec;intros x Hx;apply residue_intersection_spec;split;[exact Hx|].
    apply bounded_residues_spec in Hx;tauto.
  - apply rs_leb_spec;intros x Hx;apply residue_intersection_spec;split;[exact Hx|].
    apply residue_intersection_spec in Hx;tauto.
Qed.
Lemma narrow_interval_idempotent old fresh :
  narrow_interval (narrow_interval old fresh) fresh=narrow_interval old fresh.
Proof.
  destruct old as [|[l|] [u|]],fresh as [|[l'|] [u'|]];
    cbn [narrow_interval inormalize];try reflexivity;
    destruct(Z.leb _ _) eqn:E;cbn [narrow_interval inormalize];rewrite ?E;reflexivity.
Qed.
Lemma narrow_numeric_idempotent old fresh :
  Scalar.leb (narrow_numeric old fresh) (narrow_numeric (narrow_numeric old fresh) fresh)=true.
Proof.
  unfold Scalar.leb;apply Bool.orb_true_iff;right;apply Bool.andb_true_iff;split.
  - unfold rleb,narrow_numeric,narrow_residues;cbn [vr rleft rright].
    rewrite !narrow_residue_set_idempotent;reflexivity.
  - unfold sleb,narrow_numeric,narrow_scalar;cbn [vs fi fc].
    rewrite narrow_interval_idempotent,ileb_refl,cleb_refl;reflexivity.
Qed.
Lemma narrow_state_idempotent old fresh :
  Memory.leb (narrow_state old fresh) (narrow_state(narrow_state old fresh)fresh)=true.
Proof.
  destruct old as [old|],fresh as [fresh|];try reflexivity;cbn [narrow_state Memory.leb].
  apply memory_leb_spec;split.
  - intro x;unfold get;rewrite !narrow_cell_find;destruct(SMap.find x(env old));[|apply cell_leb_refl].
    cbn [option_map default_cell].
    unfold cell_leb,narrow_cell;cbn [may_undef numbers locations].
    rewrite narrow_numeric_idempotent;destruct(may_undef c);cbn [implb Bool.andb_true_l];
      apply forallb_forall;intros y Hy;apply string_mem_spec,Hy.
  - intros x y;unfold get_pair;rewrite !narrow_pair_find;destruct(RMap.find(x,y)(relational old));[|apply pair_leb_refl].
    cbn [option_map].
    unfold pair_leb,narrow_pair,narrow_scalar,sleb;cbn [sum_info diff_info fi fc].
    rewrite !narrow_interval_idempotent,!ileb_refl,!cleb_refl;reflexivity.
Qed.
Lemma narrowing_process_settled w c entry vars g i k todo :
  narrowing_settled w c entry vars g (NarrowingWork i (k::todo)) ->
  narrowing_settled w c entry vars g (narrowing_process w c entry vars g k todo i).
Proof.
  intro H;unfold narrowing_process;destruct(narrow_unchanged (PMap.find k i) (incoming_at w c entry vars g k i)) eqn:E.
  - intros q Hq;destruct(key_eq_dec k q) as [<-|Hne];[exact E|apply H;cbn [narrow_waiting In];intuition congruence].
  - intros q Hq;cbn [narrow_waiting narrowed] in *.
    assert(Htail:~In q todo) by (intro Hin;apply Hq,queue_keys_spec;left;exact Hin).
    assert(Hdep:~In q (dependent_keys g k)) by (intro Hin;apply Hq,queue_keys_spec;right;exact Hin).
    unfold locally_stable;rewrite find_update_point,incoming_at_frame by exact Hdep.
    destruct(key_eq_dec k q) as [<-|Hne].
    + rewrite narrow_unchanged_spec;apply narrow_state_idempotent.
    + apply H;cbn [narrow_waiting In];intuition congruence.
Qed.

Definition predecessor_get (index : PMap.t(list point)) k :=
  match PMap.find k index with Some ps => ps | None => [] end.
Definition add_predecessor p k index := PMap.add k (p::predecessor_get index k) index.
Definition index_source (row : point*list(Z*Z)) index :=
  fold_right (add_predecessor(fst row)) index (nodup key_eq_dec (snd row)).
Definition predecessor_index g := fold_right index_source (PMap.empty(list point)) g.
Definition predecessor_sources (g : list(point*list(Z*Z))) k :=
  fold_right (fun row ps => if in_dec key_eq_dec k (snd row) then fst row::ps else ps) [] g.
Definition index_correct g index := forall k, predecessor_get index k=predecessor_sources g k.
Definition indexed_incoming w c entry vars index k i :=
  fold_left (fun a p => source_contribution w c p k (lookup_state i p) a)
    (predecessor_get index k) (if key_eq_dec (point_key entry) k then initial vars else None).
Definition indexed_process w c entry vars g index k todo i :=
  let fresh:=indexed_incoming w c entry vars index k i in
  if narrow_unchanged (PMap.find k i) fresh then NarrowingWork i todo else
    NarrowingWork (update_point i k fresh) (queue_keys(dependent_keys g k)todo).

Lemma predecessor_add p k index q : predecessor_get (add_predecessor p k index) q=
  if key_eq_dec k q then p::predecessor_get index q else predecessor_get index q.
Proof.
  unfold add_predecessor,predecessor_get;destruct(key_eq_dec k q) as [<-|Hne].
  - rewrite PF.add_eq_o by (split;reflexivity);reflexivity.
  - rewrite PF.add_neq_o by (rewrite key_eq_components;congruence);reflexivity.
Qed.
Lemma predecessor_add_many p ks index q : NoDup ks ->
  predecessor_get (fold_right (add_predecessor p) index ks) q=
  if in_dec key_eq_dec q ks then p::predecessor_get index q else predecessor_get index q.
Proof.
  intro Hnd;induction Hnd as [|k ks Hnot Hnd IH];[reflexivity|].
  cbn [fold_right];rewrite predecessor_add,IH.
  destruct(key_eq_dec k q) as [E|Hne].
  - subst q;destruct(in_dec key_eq_dec k ks);[contradiction|].
    destruct(in_dec key_eq_dec k(k::ks)) as [Hfull|Hfull];[reflexivity|exfalso;apply Hfull;left;reflexivity].
  - destruct(in_dec key_eq_dec q ks) as [Htail|Htail];
      destruct(in_dec key_eq_dec q(k::ks)) as [Hfull|Hfull];try reflexivity.
    + exfalso;apply Hfull;right;exact Htail.
    + cbn [In] in Hfull;destruct Hfull;contradiction.
Qed.
Lemma predecessor_index_correct g : index_correct g (predecessor_index g).
Proof.
  intro k;induction g as [|[p ts] g IH].
  - unfold predecessor_index,predecessor_get,predecessor_sources;cbn [fold_right];rewrite PF.empty_o;reflexivity.
  - change(predecessor_get (fold_right(add_predecessor p)(predecessor_index g)(nodup key_eq_dec ts)) k=
      predecessor_sources ((p,ts)::g) k).
    rewrite predecessor_add_many by apply NoDup_nodup.
    rewrite IH;unfold predecessor_sources;cbn [fold_right fst snd].
    destruct(in_dec key_eq_dec k (nodup key_eq_dec ts)),(in_dec key_eq_dec k ts);
      try reflexivity;exfalso;rewrite nodup_In in *;contradiction.
Qed.
Lemma indexed_incoming_exact w c entry vars g index k i : index_correct g index ->
  indexed_incoming w c entry vars index k i=incoming_at w c entry vars g k i.
Proof.
  intro H;unfold indexed_incoming,incoming_at;rewrite H.
  assert(Hfold:forall g acc,
    fold_left (fun a p => source_contribution w c p k (lookup_state i p) a) (predecessor_sources g k) acc=
    fold_left (source_incoming w c k i) g acc).
  { intro rows;induction rows as [|[p ts] rows IH];intro acc;[reflexivity|].
    cbn [predecessor_sources fold_right fst snd];unfold source_incoming;cbn [fold_left fst snd].
    destruct(in_dec key_eq_dec k ts);cbn [fold_left];apply IH. }
  apply Hfold.
Qed.
Lemma indexed_process_exact w c entry vars g index k todo i : index_correct g index ->
  indexed_process w c entry vars g index k todo i=narrowing_process w c entry vars g k todo i.
Proof. intro H;unfold indexed_process,narrowing_process;rewrite indexed_incoming_exact with(g:=g) by exact H;reflexivity. Qed.

Definition narrowing_order keys vars a b := slexprod nat nat lt lt
  (narrowing_potential keys vars (narrowed a),length(narrow_waiting a))
  (narrowing_potential keys vars (narrowed b),length(narrow_waiting b)).
Lemma narrowing_order_wf keys vars : well_founded (narrowing_order keys vars).
Proof.
  unfold narrowing_order;apply(wf_inverse_image narrowing_work (nat*nat) (slexprod nat nat lt lt)
    (fun s => (narrowing_potential keys vars(narrowed s),length(narrow_waiting s)))).
  apply wf_slexprod;apply lt_wf.
Qed.
Lemma narrowing_process_support keys vars w c entry source_vars g i k todo :
  narrowing_support keys vars i ->
  narrowing_support keys vars (narrowed(narrowing_process w c entry source_vars g k todo i)).
Proof.
  intro H;unfold narrowing_process;destruct(narrow_unchanged _ _);cbn [narrowed];
    [exact H|apply update_point_support,H].
Qed.
Lemma narrowing_process_decreases keys vars w c entry source_vars g i k todo :
  narrowing_support keys vars i ->
  narrowing_order keys vars (narrowing_process w c entry source_vars g k todo i) (NarrowingWork i (k::todo)).
Proof.
  intro H;unfold narrowing_process;destruct(narrow_unchanged _ _) eqn:E;
    unfold narrowing_order;cbn [narrowed narrow_waiting length].
  - apply right_slex;lia.
  - apply left_slex;apply update_point_progress;assumption.
Qed.
Definition supported_work keys vars := {s : narrowing_work | narrowing_support keys vars (narrowed s)}.
Definition supported_work_order keys vars (a b : supported_work keys vars) :=
  narrowing_order keys vars (proj1_sig a) (proj1_sig b).
Arguments supported_work_order keys vars a b : clear implicits.
Lemma supported_work_order_wf keys vars : well_founded (supported_work_order keys vars).
Proof.
  apply(wf_inverse_image (supported_work keys vars) narrowing_work (narrowing_order keys vars) (@proj1_sig _ _)).
  apply narrowing_order_wf.
Qed.
Definition process_supported (w : Z) (c : code) (entry : point) (source_vars : list string) g index (Hindex : index_correct g index)
  keys vars (s : supported_work keys vars) (k : Z*Z) (todo : list(Z*Z)) : supported_work keys vars.
Proof.
  refine(exist _ (indexed_process w c entry source_vars g index k todo (narrowed(proj1_sig s))) _).
  rewrite indexed_process_exact by exact Hindex;apply narrowing_process_support,proj2_sig.
Defined.
Arguments process_supported w c entry source_vars g index Hindex {keys vars} s k todo.

Section WorklistIteration.
Variable (w : Z) (c : code) (entry : point) (source_vars : list string)
  (g : list(point*list(Z*Z))) (index : PMap.t(list point)) (Hindex : index_correct g index)
  (keys : list(Z*Z)) (vars : list string).
Program Fixpoint narrow_work_loop (s : supported_work keys vars)
  {wf (supported_work_order keys vars) s} : supported_work keys vars :=
  match narrow_waiting(proj1_sig s) with
  | [] => s
  | k::todo => narrow_work_loop (process_supported w c entry source_vars g index Hindex s k todo)
  end.
Next Obligation.
  unfold supported_work_order,process_supported;cbn [proj1_sig].
  rewrite indexed_process_exact by exact Hindex.
  destruct(proj1_sig s) as [i waiting] eqn:Hs;cbn [narrow_waiting narrowed] in *;subst waiting.
  apply narrowing_process_decreases;pose proof(proj2_sig s) as H;rewrite Hs in H;exact H.
Qed.
Next Obligation. apply supported_work_order_wf. Qed.
End WorklistIteration.
Arguments narrow_work_loop w c entry source_vars g index Hindex {keys vars} s.

Lemma narrow_work_loop_equation w c entry source_vars g index (Hindex : index_correct g index) keys vars (s : supported_work keys vars) :
  narrow_work_loop w c entry source_vars g index Hindex s=
  match narrow_waiting(proj1_sig s) with
  | [] => s
  | k::todo => narrow_work_loop w c entry source_vars g index Hindex (process_supported w c entry source_vars g index Hindex s k todo)
  end.
Proof.
  unfold narrow_work_loop at 1;rewrite fix_sub_eq.
  - cbn beta zeta;fold(@narrow_work_loop w c entry source_vars g index Hindex keys vars).
    generalize(@narrow_work_loop_obligation_1 w c entry source_vars g index Hindex keys vars s).
    generalize(narrow_waiting(proj1_sig s));intros [|k todo] Hproof;reflexivity.
  - intros x f h Hfh;cbn beta zeta.
    generalize(@narrow_work_loop_obligation_1 w c entry source_vars g index Hindex keys vars x).
    generalize(narrow_waiting(proj1_sig x));intros [|k todo] Hproof;cbn;[reflexivity|apply Hfh].
Qed.
Theorem narrow_work_loop_preserves w c entry source_vars g index (Hindex : index_correct g index) keys vars (P : narrowing_work->Prop) :
  (forall i k todo, narrowing_support keys vars i -> P(NarrowingWork i(k::todo)) ->
    P(narrowing_process w c entry source_vars g k todo i)) ->
  forall (s : supported_work keys vars), P(proj1_sig s) ->
    P(proj1_sig(narrow_work_loop w c entry source_vars g index Hindex s)).
Proof.
  intros Hstep s;induction s as [s IH] using(well_founded_induction (@supported_work_order_wf keys vars));intro HP.
  rewrite narrow_work_loop_equation;destruct(narrow_waiting(proj1_sig s)) as [|k todo] eqn:Hq;[exact HP|].
  apply IH.
  - unfold supported_work_order,process_supported;cbn [proj1_sig].
    rewrite indexed_process_exact by exact Hindex.
    destruct(proj1_sig s) as [i waiting] eqn:Hs;cbn [narrow_waiting narrowed] in Hq;subst waiting.
    apply narrowing_process_decreases;pose proof(proj2_sig s) as H;rewrite Hs in H;exact H.
  - unfold process_supported;cbn [proj1_sig].
    rewrite indexed_process_exact by exact Hindex.
    destruct(proj1_sig s) as [i waiting] eqn:Hs;cbn [narrow_waiting narrowed] in Hq;subst waiting.
    apply Hstep;[pose proof(proj2_sig s) as H;rewrite Hs in H;exact H|exact HP].
Qed.
Theorem narrow_work_loop_empty w c entry source_vars g index (Hindex : index_correct g index) keys vars (s : supported_work keys vars) :
  narrow_waiting(proj1_sig(narrow_work_loop w c entry source_vars g index Hindex s))=[].
Proof.
  induction s as [s IH] using(well_founded_induction (@supported_work_order_wf keys vars)).
  rewrite narrow_work_loop_equation;destruct(narrow_waiting(proj1_sig s)) as [|k todo] eqn:Hq;[exact Hq|].
  apply IH;unfold supported_work_order,process_supported;cbn [proj1_sig].
  rewrite indexed_process_exact by exact Hindex.
  destruct(proj1_sig s) as [i waiting] eqn:Hs;cbn [narrow_waiting narrowed] in Hq;subst waiting.
  apply narrowing_process_decreases;pose proof(proj2_sig s) as H;rewrite Hs in H;exact H.
Qed.

Definition initial_narrowing_work i := NarrowingWork i (narrowing_keys i).
Definition narrow w c entry vars i :=
  let g:=dependency_graph c in let index:=predecessor_index g in narrowed (proj1_sig
  (narrow_work_loop w c entry vars g index (predecessor_index_correct g)
    (exist _ (initial_narrowing_work i) (narrowing_initial_support i)))).

Lemma initial_narrowing_settled w c entry vars g i :
  narrowing_settled w c entry vars g (initial_narrowing_work i).
Proof.
  intros k Hnot;unfold locally_stable;cbn [initial_narrowing_work narrowed narrow_waiting] in *.
  destruct(PMap.find k i) as [a|] eqn:Hk;[|reflexivity].
  exfalso;apply Hnot;unfold narrowing_keys;apply in_map_iff;exists(k,a);split;[reflexivity|apply p_elements_find,Hk].
Qed.
Theorem narrow_stabilizes w c entry vars i :
  let out:=narrow w c entry vars i in
  included out (narrowing_step w c entry vars out)=true /\
  included (narrowing_step w c entry vars out) out=true.
Proof.
  split;[|apply narrow_invariant_reductive].
  set(s:=narrow_work_loop w c entry vars (dependency_graph c) (predecessor_index(dependency_graph c))
    (predecessor_index_correct(dependency_graph c))
    (exist _ (initial_narrowing_work i) (narrowing_initial_support i))).
  assert(Hsettled:narrowing_settled w c entry vars (dependency_graph c) (proj1_sig s)).
  { unfold s;apply narrow_work_loop_preserves;[intros;apply narrowing_process_settled;assumption|apply initial_narrowing_settled]. }
  assert(Hempty:narrow_waiting(proj1_sig s)=[]) by (unfold s;apply narrow_work_loop_empty).
  change(included (narrowed(proj1_sig s)) (narrowing_step w c entry vars (narrowed(proj1_sig s)))=true).
  apply included_spec;intro k;unfold narrowing_step;rewrite narrow_invariant_find.
  specialize(Hsettled k ltac:(rewrite Hempty;cbn;tauto)).
  unfold locally_stable in Hsettled;rewrite narrow_unchanged_spec,incoming_at_exact in Hsettled;exact Hsettled.
Qed.
Theorem narrow_sound w c entry vars i : 0<=w -> covers_reachable w c entry i ->
  covers_reachable w c entry (narrow w c entry vars i).
Proof.
  intros Hw Hi;unfold narrow;apply(@narrow_work_loop_preserves w c entry vars (dependency_graph c) _ _ _ _
    (fun s => covers_reachable w c entry (narrowed s)));[|exact Hi].
  intros j k todo Hs Hcover;unfold narrowing_process;destruct(narrow_unchanged _ _);cbn [narrowed] in *;
    [exact Hcover|apply update_point_sound;assumption].
Qed.
Theorem narrow_reductive w c entry vars i : included (narrow w c entry vars i) i=true.
Proof.
  unfold narrow;apply(@narrow_work_loop_preserves w c entry vars (dependency_graph c) _ _ _ _
    (fun s => included (narrowed s) i=true));[|apply included_refl].
  intros j k todo Hs Hle;unfold narrowing_process;destruct(narrow_unchanged _ _);cbn [narrowed] in *;[exact Hle|].
  eapply included_trans;[apply update_point_reductive|exact Hle].
Qed.

Print Assumptions narrow_sound.
Print Assumptions narrow_stabilizes.
