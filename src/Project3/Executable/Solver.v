From DAnalyzer.Project3.Executable Require Export DomainClosure.
From Stdlib Require Import Program.Wf NArith Nnat Wellfounded Lexicographic_Product Relation_Operators.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Record queue := Queue { front : list point; back : list point; pending : PMap.t unit }.

Definition empty_queue := Queue [] [] (PMap.empty unit).

Definition enqueue p q := if PMap.mem (point_key p) (pending q) then q else
  Queue (front q) (p::back q) (PMap.add (point_key p) tt (pending q)).

Definition dequeue q := match front q with
| p::ps => Some (p,Queue ps (back q) (PMap.remove (point_key p) (pending q)))
| [] => match rev (back q) with
  | [] => None | p::ps => Some (p,Queue ps [] (PMap.remove (point_key p) (pending q))) end
end.

Record work := Work {
  current : invariant;
  counts : PMap.t N;
  waiting : queue;
  updates : N;
  widenings : N;
  ancestry : PMap.t (PMap.t unit);
  residue_growths : PMap.t N
}.

Definition count_at cs p := match PMap.find (point_key p) cs with Some n => n | None => 0%N end.

Record residue_policy := ResiduePolicy {
  residue_ceiling : nat; residue_delay : N; track_cycles : bool
}.
Definition default_residue_policy := ResiduePolicy residue_widen_limit 2%N true.
Definition ancestors_at s p := match PMap.find (point_key p) (ancestry s) with
| Some ps => ps | None => PMap.empty unit end.
Definition cyclic_contribution s source target :=
  point_eqb target source || PMap.mem (point_key target) (ancestors_at s source).
Definition extend_ancestry (old inherited : PMap.t unit) :=
  if PMap.is_empty old then inherited else
  PMap.fold (fun k _ result => PMap.add k tt result) inherited old.
Definition has_residue_growth (old fresh : state) := match old,fresh with
| Some a,Some b => existsb (fun binding =>
    negb(rleb (vr(numbers(snd binding))) (vr(numbers(get(env a)(fst binding)))))) (SMap.elements(env b))
| None,Some _ => true | _,None => false end.
Definition residue_limit_at cfg s source target :=
  if track_cycles cfg && cyclic_contribution s source target then
    Some (if N.leb (residue_delay cfg) (count_at (residue_growths s) target)
      then 0%nat else residue_ceiling cfg)
  else None.
Definition rewait s q := Work (current s) (counts s) q (updates s) (widenings s)
  (ancestry s) (residue_growths s).

Fixpoint expression_thresholds e := match e with
| Lit n => [n-1;n;n+1]
| Neg e | Pos e => expression_thresholds e
| Binary _ a b => expression_thresholds a ++ expression_thresholds b
| _ => [] end.

Definition interval_endpoints i := match i with
| IEmpty => []
| IRange l u =>
    (match l with Some z => [z] | None => [] end) ++
    (match u with Some z => [z] | None => [] end)
end.

Definition scaled_thresholds e := match e with
| Binary op (Binary Mul k (Var _)) r =>
    match signed_literal k,signed_literal r with
    | Some c,Some z =>
        interval_endpoints (inverse_scale c (projection op true (iconst z))) ++
        interval_endpoints (inverse_scale c (projection op false (iconst z)))
    | _,_ => []
    end
| _ => []
end.

Definition thresholds w (c : code) := nodup Z.eq_dec
  ((if exact_integers w then [] else [-half w;half w-1]) ++ [0;122;123;124] ++
    flat_map (fun binding => match snd binding with
    | ITest e _ _ => (if exact_integers w then scaled_thresholds e else []) ++ expression_thresholds e
    | ISet _ e _ | IWrite _ e _ | IJump e => expression_thresholds e
    | _ => [] end) c).

(* Explicit instruction targets are included as well, so the iteration is
   total even for a hand-constructed, unvalidated CFG. *)
Definition instruction_targets i := match i with
| ISet _ _ q | IWrite _ _ q | INop q => [q]
| ITest _ p q => [p;q] | IJump _ => [] end.

(* A forward CFG without jumps cannot contain a cycle. This cheap fast path
   avoids maintaining dependency histories for ordinary straight-line code. *)
Definition backward_target source target := match source,target with
| Normal p,Normal q | Normal p,Ghost q | Ghost p,Normal q | Ghost p,Ghost q => Z.leb q p
| _,_ => false end.
Definition possible_cycles (c : code) := existsb (fun binding =>
  match snd binding with IJump _ => true | instruction =>
    existsb (backward_target (fst binding)) (instruction_targets instruction) end) c.
Definition index_points ps :=
  fold_right (fun p index => PMap.add (point_key p) tt index) (PMap.empty unit) ps.

Definition solver_points c := index_points
  (points c ++ flat_map (fun binding => instruction_targets (snd binding)) c).

Definition ranked_points (index : PMap.t unit) :=
  map (fun binding => key_point (fst binding)) (PMap.elements index).

Definition local_rank ts vars delay n a : rank :=
  let r:=memory_rank ts vars a in
  (N.sub delay n,(fst(snd r),(fst(snd(snd r)),snd(snd(snd r))))).
Definition work_rank ts vars ps delay s := rank_sum
  (fun p => local_rank ts vars delay (count_at (counts s) p) (lookup_state (current s) p))
  (ranked_points ps).
Definition queue_length q := (List.length (front q)+List.length (back q))%nat.
Definition work_order ts vars ps delay a b :=
  slexprod rank nat rank_lt lt
    (work_rank ts vars ps delay a,queue_length(waiting a))
    (work_rank ts vars ps delay b,queue_length(waiting b)).

Definition contribute ts (vars : list string) (ps : PMap.t unit) (delay : N) cfg source (s : work)
    (contribution : point*state) :=
  let '(p,a):=contribution in
  match a with
  | None => s
  | Some _ =>
  if PMap.mem (point_key p) ps then
  let old:=lookup_state (current s) p in
  if Memory.leb a old then s else
  let n:=count_at (counts s) p in
  let widening:=N.leb delay n in
  let next:=if widening then Memory.widen_with (residue_limit_at cfg s source p) ts old a else Memory.join old a in
  Work (put (current s) p next) (PMap.add (point_key p) (N.succ n) (counts s))
    (enqueue p (waiting s)) (N.succ (updates s))
    (if widening then N.succ (widenings s) else widenings s)
    (if track_cycles cfg then PMap.add (point_key p)
      (extend_ancestry (ancestors_at s p) (PMap.add (point_key source) tt (ancestors_at s source))) (ancestry s)
      else ancestry s)
    (if track_cycles cfg && cyclic_contribution s source p && has_residue_growth old a
      then PMap.add (point_key p) (N.succ(count_at(residue_growths s)p)) (residue_growths s)
      else residue_growths s)
  else s
  end.

Definition process w c ts vars ps delay cfg p s :=
  fold_left (contribute ts vars ps delay cfg p) (successors w c p (lookup_state (current s) p)) s.

(* Termination lemmas are needed by the executable well-founded recursion. *)

Lemma index_points_mem ps p :
  PMap.mem (point_key p) (index_points ps)=true <-> In p ps.
Proof.
  induction ps as [|q ps IH];cbn [index_points fold_right In].
  - rewrite PF.empty_a;split;[discriminate|contradiction].
  - destruct (point_eq_dec p q) as [->|Hne].
    + rewrite PF.add_eq_b by (split;reflexivity);tauto.
    + rewrite PF.add_neq_b.
      * rewrite IH;intuition congruence.
      * intros [Htag Hlabel];apply Hne,point_key_injective.
        destruct p,q;cbn in *;congruence.
Qed.

Lemma ranked_points_contains ps p :
  PMap.mem (point_key p) ps=true -> In p (ranked_points ps).
Proof.
  intro H. apply PMap.mem_2 in H. destruct H as [u Hu].
  apply in_map_iff. exists (point_key p,u);split.
  - apply point_key_roundtrip.
  - apply p_elements_find,PMap.find_1,Hu.
Qed.

Lemma lookup_put_same i p a : lookup_state (put i p a) p=a.
Proof.
  unfold lookup_state,put. destruct a;[apply PF.add_eq_o|apply PF.remove_eq_o];split;reflexivity.
Qed.

Lemma lookup_put_other i p q a : q<>p -> lookup_state (put i p a) q=lookup_state i q.
Proof.
  intro H. unfold lookup_state,put. destruct a;[apply PF.add_neq_o|apply PF.remove_neq_o];
    intros [H1 H2];apply H;apply point_key_injective;destruct p,q;cbn in *;congruence.
Qed.

Lemma count_add_same cs p n : count_at (PMap.add (point_key p) n cs) p=n.
Proof. unfold count_at. rewrite PF.add_eq_o by (split;reflexivity). reflexivity. Qed.

Lemma count_add_other cs p q n : q<>p -> count_at (PMap.add (point_key p) n cs) q=count_at cs q.
Proof.
  intro H. unfold count_at. rewrite PF.add_neq_o;[reflexivity|].
  intros [H1 H2];apply H;apply point_key_injective;destruct p,q;cbn in *;congruence.
Qed.

Lemma memory_rank_head ts vars a : fst(memory_rank ts vars a)=0%N.
Proof.
  destruct a as [a|];[|reflexivity]. unfold memory_rank,rank_add;cbn [fst snd].
  assert (Hz:forall A (f:A->rank) xs, (forall x, In x xs -> fst(f x)=0%N) ->
    fst(rank_sum f xs)=0%N).
  { intros A f xs. induction xs as [|x xs IH];intro H;[reflexivity|].
    change (fst(f x)+fst(rank_sum f xs)=0)%N.
    rewrite (H x (or_introl eq_refl)),IH;[reflexivity|intros;apply H;right;assumption]. }
  rewrite !Hz;[reflexivity| |].
  - intros x Hx. apply Hz. intros y Hy. reflexivity.
  - intros x Hx. reflexivity.
Qed.

Definition work_valid vars s := forall p, state_valid vars (lookup_state (current s) p).
Definition valid_work vars := {s : work | work_valid vars s}.

Lemma put_state_valid vars i p a :
  (forall q, state_valid vars (lookup_state i q)) -> state_valid vars a ->
  forall q, state_valid vars (lookup_state (put i p a) q).
Proof.
  intros Hi Ha q;destruct (point_eq_dec q p) as [->|Hne];
    [rewrite lookup_put_same;exact Ha|rewrite lookup_put_other by assumption;apply Hi].
Qed.

Lemma contribute_valid ts vars ps delay cfg source s contribution : work_valid vars s ->
  state_valid vars (snd contribution) -> work_valid vars (contribute ts vars ps delay cfg source s contribution).
Proof.
  destruct contribution as [p [a|]];intros Hs Ha;unfold contribute;[|exact Hs].
  destruct (PMap.mem (point_key p) ps);[|exact Hs]. destruct (Memory.leb (Some a) _) eqn:Hle;[exact Hs|].
  unfold work_valid;cbn [current];apply put_state_valid;[exact Hs|].
  destruct (N.leb delay _);[apply state_widen_valid|apply state_join_valid];[apply Hs|exact Ha|apply Hs|exact Ha].
Qed.

Lemma fold_contribute_valid ts vars ps delay cfg source xs s : work_valid vars s ->
  (forall contribution, In contribution xs -> state_valid vars (snd contribution)) ->
  work_valid vars (fold_left (contribute ts vars ps delay cfg source) xs s).
Proof.
  revert s;induction xs as [|a xs IH];intros s Hs Hxs;[exact Hs|].
  cbn [fold_left];apply IH;[apply contribute_valid;[exact Hs|apply Hxs;left;reflexivity]|].
  intros b Hb;apply Hxs;right;exact Hb.
Qed.

Lemma process_valid w c ts vars ps delay cfg p s : code_scoped c vars -> work_valid vars s ->
  work_valid vars (process w c ts vars ps delay cfg p s).
Proof.
  intros Hcode Hs;unfold process;apply fold_contribute_valid;[exact Hs|].
  intros [q b] Hb;cbn [snd];eapply successors_valid;[exact Hcode|apply Hs|exact Hb].
Qed.

Lemma local_rank_progress limit ts vars delay n old a : state_valid vars old -> state_valid vars a ->
  Memory.leb a old=false ->
  rank_lt (local_rank ts vars delay (N.succ n)
    (if N.leb delay n then Memory.widen_with limit ts old a else Memory.join old a))
    (local_rank ts vars delay n old).
Proof.
  intros Hold Ha Hnot;unfold local_rank;destruct (N.leb delay n) eqn:Hdelay.
  - apply N.leb_le in Hdelay.
    pose proof (@state_widen_decreases limit ts vars old a Hold Ha Hnot) as Hr.
    apply rank_lt_spec in Hr;rewrite !memory_rank_head in Hr.
    apply rank_lt_spec;cbn [fst snd].
    assert (N.sub delay n=0)%N by lia.
    assert (N.sub delay (N.succ n)=0)%N by lia;intuition lia.
  - apply N.leb_gt in Hdelay;apply rank_lt_spec;cbn [fst snd];left;lia.
Qed.

Lemma contribute_progress ts vars ps delay cfg source s contribution : work_valid vars s ->
  state_valid vars (snd contribution) ->
  let next:=contribute ts vars ps delay cfg source s contribution in
  next=s \/ rank_lt (work_rank ts vars ps delay next) (work_rank ts vars ps delay s).
Proof.
  destruct contribution as [p [a|]];intros Hs Ha;unfold contribute;[|left;reflexivity].
  destruct (PMap.mem (point_key p) ps) eqn:Hp;[|left;reflexivity].
  destruct (Memory.leb (Some a) (lookup_state (current s) p)) eqn:Hskip;[left;reflexivity|].
  right;unfold work_rank;eapply (rank_sum_lt point_eq_dec (ranked_points ps) _ _ (p:=p));
    [apply ranked_points_contains;exact Hp| |].
  - cbn [current counts];rewrite lookup_put_same,count_add_same;apply local_rank_progress;[apply Hs|exact Ha|exact Hskip].
  - intros q Hne;cbn [current counts];rewrite lookup_put_other,count_add_other by assumption;reflexivity.
Qed.

Lemma fold_contribute_progress ts vars ps delay cfg source xs s : work_valid vars s ->
  (forall contribution, In contribution xs -> state_valid vars (snd contribution)) ->
  fold_left (contribute ts vars ps delay cfg source) xs s=s \/
  rank_lt (work_rank ts vars ps delay (fold_left (contribute ts vars ps delay cfg source) xs s))
    (work_rank ts vars ps delay s).
Proof.
  revert s;induction xs as [|x xs IH];intros s Hs Hxs;[left;reflexivity|].
  assert (Hx:state_valid vars (snd x)) by (apply Hxs;left;reflexivity).
  assert (Htail:forall y, In y xs -> state_valid vars (snd y)) by (intros y Hy;apply Hxs;right;exact Hy).
  cbn [fold_left]. destruct (IH (contribute ts vars ps delay cfg source s x)
    (@contribute_valid ts vars ps delay cfg source s x Hs Hx) Htail) as [Heq|Hlt];
    destruct (@contribute_progress ts vars ps delay cfg source s x Hs Hx) as [Hsame|Hstep].
  - left;congruence.
  - right;now rewrite Heq.
  - right;rewrite Hsame in Hlt |- *;exact Hlt.
  - right;eapply rank_lt_trans;eassumption.
Qed.

Lemma process_progress w c ts vars ps delay cfg p s : code_scoped c vars -> work_valid vars s ->
  process w c ts vars ps delay cfg p s=s \/
  rank_lt (work_rank ts vars ps delay (process w c ts vars ps delay cfg p s)) (work_rank ts vars ps delay s).
Proof.
  intros Hcode Hs;unfold process;apply fold_contribute_progress;[exact Hs|].
  intros [q b] Hb;cbn [snd];eapply successors_valid;[exact Hcode|apply Hs|exact Hb].
Qed.

Lemma dequeue_shortens q p rest : dequeue q=Some(p,rest) ->
  (queue_length rest < queue_length q)%nat.
Proof.
  destruct q as [f b m]. destruct f as [|x xs];cbn [dequeue front back pending].
  - destruct (rev b) as [|y ys] eqn:Hrev;[discriminate|]. intro H;inversion H;subst.
    unfold queue_length;cbn [front back]. pose proof (length_rev b) as Hl. rewrite Hrev in Hl;cbn in Hl;lia.
  - intro H;inversion H;subst. unfold queue_length;simpl;lia.
Qed.

Lemma work_order_wf ts vars ps delay : well_founded (work_order ts vars ps delay).
Proof.
  unfold work_order. apply (wf_inverse_image work (rank*nat)
    (slexprod rank nat rank_lt lt)
    (fun s => (work_rank ts vars ps delay s,queue_length(waiting s)))).
  apply wf_slexprod;[apply rank_lt_wf|apply lt_wf].
Qed.

Lemma process_decreases w c ts vars ps delay cfg s p q : code_scoped c vars -> work_valid vars s ->
  dequeue (waiting s)=Some(p,q) ->
  work_order ts vars ps delay
    (process w c ts vars ps delay cfg p (rewait s q)) s.
Proof.
  intros Hcode Hvalid Hpop.
  destruct (@process_progress w c ts vars ps delay cfg p
    (rewait s q) Hcode Hvalid) as [Heq|Hlt].
  - rewrite Heq;unfold work_order;cbn [waiting];apply right_slex;eapply dequeue_shortens;exact Hpop.
  - unfold work_order;apply left_slex;exact Hlt.
Qed.

Definition valid_work_order ts vars ps delay (a b : valid_work vars) :=
  work_order ts vars ps delay (proj1_sig a) (proj1_sig b).
Arguments valid_work_order ts vars ps delay a b : clear implicits.

Lemma valid_work_order_wf ts vars ps delay : well_founded (valid_work_order ts vars ps delay).
Proof.
  apply (wf_inverse_image (valid_work vars) work (work_order ts vars ps delay) (@proj1_sig _ _)).
  apply work_order_wf.
Qed.

Definition process_valid_work w c ts vars ps delay cfg (Hcode : code_scoped c vars)
  (s : valid_work vars) p q : valid_work vars :=
  exist _ (process w c ts vars ps delay cfg p
    (rewait (proj1_sig s) q))
    (@process_valid w c ts vars ps delay cfg p
      (rewait (proj1_sig s) q)
      Hcode (proj2_sig s)).

Section Iteration.
Variable (w : Z) (c : code) (ts : list Z) (vars : list string) (ps : PMap.t unit) (delay : N).
Variable (cfg : residue_policy).
Variable Hcode : code_scoped c vars.

Program Fixpoint solve_loop (s : valid_work vars)
  {wf (valid_work_order ts vars ps delay) s} : valid_work vars :=
  match dequeue (waiting (proj1_sig s)) with
  | None => s
  | Some (p,q) => solve_loop (process_valid_work w ts ps delay cfg Hcode s p q)
  end.
Next Obligation.
  unfold valid_work_order,process_valid_work;cbn [proj1_sig];apply process_decreases;
    [exact Hcode|apply proj2_sig|symmetry;assumption].
Qed.
Next Obligation. apply valid_work_order_wf. Qed.

End Iteration.

Definition solve w c delay cfg vars (Hcode : code_scoped c vars) s (Hs : work_valid vars s) : work :=
  let cfg:=ResiduePolicy (residue_ceiling cfg) (residue_delay cfg)
    (track_cycles cfg && possible_cycles c) in
  proj1_sig (solve_loop w (thresholds w c) (solver_points c) delay cfg Hcode (exist _ s Hs)).

Definition start entry vars := Work (put (PMap.empty abstract_memory) entry (initial vars))
  (PMap.empty N) (enqueue entry empty_queue) 0%N 0%N (PMap.empty (PMap.t unit)) (PMap.empty N).

Lemma start_valid entry vars : work_valid vars (start entry vars).
Proof.
  unfold work_valid,start;cbn [current];apply put_state_valid;[|apply initial_valid].
  intro p;unfold lookup_state;rewrite PF.empty_o;exact I.
Qed.

(* Lemmas and theorems. *)

Lemma solve_loop_equation w c ts vars ps delay cfg (Hcode : code_scoped c vars) s :
  solve_loop w ts ps delay cfg Hcode s =
  match dequeue (waiting (proj1_sig s)) with
  | None => s
  | Some (p,q) => solve_loop w ts ps delay cfg Hcode (process_valid_work w ts ps delay cfg Hcode s p q)
  end.
Proof.
  unfold solve_loop at 1;rewrite fix_sub_eq.
  - cbn beta zeta;fold (solve_loop w ts ps delay cfg Hcode);cbn [proj1_sig].
    destruct (dequeue (waiting (proj1_sig s))) as [[p q]|];reflexivity.
  - intros x f g Hfg;cbn beta zeta.
    generalize (solve_loop_obligation_1 w ts ps delay cfg Hcode x).
    generalize (dequeue (waiting (proj1_sig x)));intros [[p q]|] Hproof;cbn;[apply Hfg|reflexivity].
Qed.

Theorem solve_loop_stabilizes w c ts vars ps delay cfg (Hcode : code_scoped c vars) s :
  dequeue (waiting (proj1_sig (solve_loop w ts ps delay cfg Hcode s)))=None.
Proof.
  induction s using (well_founded_induction (@valid_work_order_wf ts vars ps delay)).
  rewrite solve_loop_equation;destruct (dequeue (waiting (proj1_sig s))) as [[p q]|] eqn:Hpop.
  - apply H;unfold valid_work_order,process_valid_work;cbn [proj1_sig].
    apply process_decreases;[exact Hcode|apply proj2_sig|exact Hpop].
  - exact Hpop.
Qed.

Theorem solve_stabilizes w c delay cfg vars (Hcode : code_scoped c vars) (s : work) (Hs : work_valid vars s) :
  dequeue (waiting (@solve w c delay cfg vars Hcode s Hs))=None.
Proof. apply solve_loop_stabilizes. Qed.

Theorem solve_valid w c delay cfg vars (Hcode : code_scoped c vars) (s : work) (Hs : work_valid vars s) :
  work_valid vars (@solve w c delay cfg vars Hcode s Hs).
Proof. unfold solve;apply proj2_sig. Qed.

Theorem solve_loop_preserves w c ts vars ps delay cfg (Hcode : code_scoped c vars) (P : work -> Prop) :
  (forall s p q, work_valid vars s -> dequeue (waiting s)=Some(p,q) -> P s ->
    P (process w c ts vars ps delay cfg p (rewait s q))) ->
  forall s, P (proj1_sig s) -> P (proj1_sig (solve_loop w ts ps delay cfg Hcode s)).
Proof.
  intros Hstep s;induction s as [s IH] using (well_founded_induction (@valid_work_order_wf ts vars ps delay));intro HP.
  rewrite solve_loop_equation;destruct (dequeue (waiting (proj1_sig s))) as [[p q]|] eqn:Hpop;[|exact HP].
  apply IH.
  - unfold valid_work_order,process_valid_work;cbn [proj1_sig];apply process_decreases;
      [exact Hcode|apply proj2_sig|exact Hpop].
  - unfold process_valid_work;cbn [proj1_sig];apply Hstep;[apply proj2_sig|exact Hpop|exact HP].
Qed.

