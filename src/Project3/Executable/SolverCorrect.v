From DAnalyzer.Project3.Executable Require Export Solver.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition queue_members q := front q ++ rev(back q).
Definition queue_ok q := NoDup(queue_members q) /\
  forall p, PMap.mem (point_key p) (pending q)=true <-> In p (queue_members q).
Definition invariant_le a b := forall p, Memory.leb (lookup_state a p) (lookup_state b p)=true.
Definition edge_closed w c i p := forall q b, In (q,b) (successors w c p (lookup_state i p)) ->
  Memory.leb b (lookup_state i q)=true.
Definition closed_except w c exception s := forall p, In p (points c) ->
  p=exception \/ In p (queue_members(waiting s)) \/ edge_closed w c (current s) p.
Definition work_correct w c entry vars s := queue_ok(waiting s) /\
  Memory.leb (initial vars) (lookup_state (current s) entry)=true /\
  forall p, In p (points c) -> In p (queue_members(waiting s)) \/ edge_closed w c (current s) p.

(* Lemmas and theorems. *)

Lemma point_key_neq p q : p<>q ->
  ~(fst(point_key p)=fst(point_key q) /\ snd(point_key p)=snd(point_key q)).
Proof.
  intros H [Htag Hlabel];apply H,point_key_injective;destruct p,q;cbn in *;congruence.
Qed.

Lemma pending_add_same (m : PMap.t unit) p : PMap.mem (point_key p) (PMap.add (point_key p) tt m)=true.
Proof. apply PF.add_eq_b;split;reflexivity. Qed.

Lemma pending_add_other (m : PMap.t unit) p q : q<>p ->
  PMap.mem (point_key q) (PMap.add (point_key p) tt m)=PMap.mem (point_key q) m.
Proof. intro H;apply PF.add_neq_b;apply point_key_neq;congruence. Qed.

Lemma pending_remove_same (m : PMap.t unit) p : PMap.mem (point_key p) (PMap.remove (point_key p) m)=false.
Proof. apply PF.remove_eq_b;split;reflexivity. Qed.

Lemma pending_remove_other (m : PMap.t unit) p q : q<>p ->
  PMap.mem (point_key q) (PMap.remove (point_key p) m)=PMap.mem (point_key q) m.
Proof. intro H;apply PF.remove_neq_b;apply point_key_neq;congruence. Qed.

Lemma empty_queue_ok : queue_ok empty_queue.
Proof.
  split;[constructor|intro p;unfold empty_queue,queue_members;cbn [front back pending rev app]].
  rewrite PF.empty_a;split;[discriminate|contradiction].
Qed.

Lemma enqueue_members p q : queue_ok q ->
  queue_members(enqueue p q)=if in_dec point_eq_dec p (queue_members q)
    then queue_members q else queue_members q++[p].
Proof.
  intros [Hnodup Hmem];unfold enqueue;destruct (PMap.mem (point_key p) (pending q)) eqn:Hp;
    destruct (in_dec point_eq_dec p (queue_members q)) as [Hin|Hout].
  - reflexivity.
  - exfalso;apply Hout,Hmem,Hp.
  - exfalso;apply Hmem in Hin;congruence.
  - unfold queue_members;cbn [front back rev];rewrite app_assoc;reflexivity.
Qed.

Lemma enqueue_contains p q : queue_ok q -> In p (queue_members(enqueue p q)).
Proof.
  intro H;rewrite enqueue_members by exact H;destruct (in_dec point_eq_dec p (queue_members q));
    [assumption|apply in_app_iff;right;left;reflexivity].
Qed.

Lemma enqueue_monotone p q : queue_ok q -> incl (queue_members q) (queue_members(enqueue p q)).
Proof.
  intros H x Hx;rewrite enqueue_members by exact H;destruct (in_dec point_eq_dec p (queue_members q));
    [exact Hx|apply in_app_iff;left;exact Hx].
Qed.

Lemma enqueue_ok p q : queue_ok q -> queue_ok(enqueue p q).
Proof.
  intros Hq;destruct Hq as [Hnodup Hmem];unfold enqueue.
  destruct (PMap.mem (point_key p) (pending q)) eqn:Hp;[split;assumption|].
  assert (Hnot:~In p (queue_members q)) by (intro Hin;apply Hmem in Hin;congruence).
  split.
  - unfold queue_members;cbn [front back rev];rewrite app_assoc.
    change (NoDup (queue_members q++[p])). apply NoDup_app;repeat split;try assumption.
    + constructor;[intro H;contradiction|constructor].
    + intros x Hx [Heq|H];[subst;contradiction|contradiction].
  - intro x;unfold queue_members;cbn [front back rev pending];rewrite app_assoc.
    change (PMap.mem (point_key x) (PMap.add (point_key p) tt (pending q))=true <->
      In x (queue_members q++[p])). rewrite in_app_iff;cbn [In].
    destruct (point_eq_dec x p) as [->|Hne].
    + rewrite pending_add_same;tauto.
    + rewrite pending_add_other by exact Hne;rewrite Hmem;intuition congruence.
Qed.

Lemma dequeue_members q p rest : dequeue q=Some(p,rest) -> queue_members q=p::queue_members rest.
Proof.
  destruct q as [f b m];destruct f as [|x xs];cbn [dequeue front back pending].
  - destruct (rev b) as [|x xs] eqn:Hrev;[discriminate|]. intro H;inversion H;subst.
    unfold queue_members;cbn [front back rev app];rewrite Hrev,app_nil_r;reflexivity.
  - intro H;inversion H;subst;reflexivity.
Qed.

Lemma dequeue_pending q p rest : dequeue q=Some(p,rest) ->
  pending rest=PMap.remove (point_key p) (pending q).
Proof.
  destruct q as [f b m];destruct f as [|x xs];cbn [dequeue front back pending].
  - destruct (rev b) as [|x xs];[discriminate|];intro H;inversion H;reflexivity.
  - intro H;inversion H;reflexivity.
Qed.

Lemma dequeue_ok q p rest : queue_ok q -> dequeue q=Some(p,rest) -> queue_ok rest.
Proof.
  intros [Hnodup Hmem] Hpop;pose proof (@dequeue_members q p rest Hpop) as Hmembers.
  rewrite Hmembers in Hnodup;inversion Hnodup as [|head tail Hnot Htail];subst.
  split;[exact Htail|intro x;rewrite (@dequeue_pending q p rest Hpop)].
  destruct (point_eq_dec x p) as [->|Hne].
  - rewrite pending_remove_same;split;[discriminate|intro H;contradiction].
  - rewrite pending_remove_other by exact Hne;rewrite Hmem,Hmembers;cbn [In];intuition congruence.
Qed.

Lemma dequeue_empty_members q : dequeue q=None -> queue_members q=[].
Proof.
  destruct q as [f b m];destruct f as [|x xs];cbn [dequeue front back pending];[|discriminate].
  destruct (rev b) as [|x xs] eqn:Hrev;[|discriminate];intros _.
  unfold queue_members;cbn [front back app];exact Hrev.
Qed.

Lemma invariant_le_refl a : invariant_le a a.
Proof. intro p;apply state_leb_refl. Qed.

Lemma invariant_le_trans a b c : invariant_le a b -> invariant_le b c -> invariant_le a c.
Proof. intros H G p;eapply state_leb_trans;[apply H|apply G]. Qed.

Lemma contribute_correct ts vars ps delay cfg source s p a : work_valid vars s -> state_valid vars a ->
  queue_ok(waiting s) -> PMap.mem (point_key p) ps=true ->
  let next:=contribute ts vars ps delay cfg source s (p,a) in
  queue_ok(waiting next) /\ invariant_le (current s) (current next) /\
  incl (queue_members(waiting s)) (queue_members(waiting next)) /\
  (forall r, ~In r (queue_members(waiting next)) -> lookup_state (current next) r=lookup_state (current s) r) /\
  Memory.leb a (lookup_state (current next) p)=true.
Proof.
  intros Hs Ha Hqueue Hp;unfold contribute.
  destruct a as [a|].
  2: split;[exact Hqueue|split;[apply invariant_le_refl|split;[intros x Hx;exact Hx|split;reflexivity]]].
  rewrite Hp.
  destruct (Memory.leb (Some a) (lookup_state (current s) p)) eqn:Hskip.
  - split;[exact Hqueue|split;[apply invariant_le_refl|split;[intros x Hx;exact Hx|split;[intros;reflexivity|exact Hskip]]]].
  - set (next:=if N.leb delay (count_at (counts s) p) then
      Memory.widen_with (residue_limit_at cfg s source p) ts (lookup_state (current s) p) (Some a)
      else Memory.join (lookup_state (current s) p) (Some a)).
    assert (Hupper:Memory.leb (lookup_state (current s) p) next=true /\ Memory.leb (Some a) next=true).
    { unfold next;destruct (N.leb _ _);[apply state_widen_upper with (vars:=vars)|apply state_join_upper with (vars:=vars)];
        [apply Hs|exact Ha|apply Hs|exact Ha]. }
    cbn [waiting current]. split;[apply enqueue_ok,Hqueue|split].
    + intro r;destruct (point_eq_dec r p) as [->|Hne].
      * rewrite lookup_put_same;exact(proj1 Hupper).
      * rewrite lookup_put_other by exact Hne;apply state_leb_refl.
    + split;[apply enqueue_monotone,Hqueue|split].
      * intros r Hnot;rewrite lookup_put_other;[reflexivity|].
        intro Heq;subst r;apply Hnot,enqueue_contains,Hqueue.
      * rewrite lookup_put_same;exact(proj2 Hupper).
Qed.

Lemma fold_contribute_correct ts vars ps delay cfg source xs s : work_valid vars s -> queue_ok(waiting s) ->
  (forall p a, In (p,a) xs -> state_valid vars a /\ PMap.mem (point_key p) ps=true) ->
  let next:=fold_left (contribute ts vars ps delay cfg source) xs s in
  queue_ok(waiting next) /\ invariant_le (current s) (current next) /\
  incl (queue_members(waiting s)) (queue_members(waiting next)) /\
  (forall r, ~In r (queue_members(waiting next)) -> lookup_state (current next) r=lookup_state (current s) r) /\
  (forall p a, In (p,a) xs -> Memory.leb a (lookup_state (current next) p)=true).
Proof.
  revert s;induction xs as [|[p a] xs IH];intros s Hs Hqueue Hxs;[|].
  - split;[exact Hqueue|split;[apply invariant_le_refl|split;[intros x Hx;exact Hx|split;[intros;reflexivity|intros p a H;contradiction]]]].
  - destruct (Hxs p a (or_introl eq_refl)) as [Ha Hp].
    assert (Hhead:=@contribute_correct ts vars ps delay cfg source s p a Hs Ha Hqueue Hp).
    destruct Hhead as [Hq1 [Hle1 [Hincl1 [Hframe1 Hcover1]]]].
    assert (Hs1:work_valid vars (contribute ts vars ps delay cfg source s (p,a)))
      by (apply contribute_valid;[exact Hs|exact Ha]).
    assert (Htail:forall q b, In (q,b) xs -> state_valid vars b /\ PMap.mem (point_key q) ps=true)
      by (intros q b Hb;apply Hxs;right;exact Hb).
    destruct (IH (contribute ts vars ps delay cfg source s (p,a)) Hs1 Hq1 Htail)
      as [Hq2 [Hle2 [Hincl2 [Hframe2 Hcover2]]]].
    cbn [fold_left]. split;[exact Hq2|split].
    + eapply invariant_le_trans;eassumption.
    + split.
      * intros x Hx;apply Hincl2,Hincl1,Hx.
      * split.
        -- intros r Hnot;rewrite Hframe2 by exact Hnot;apply Hframe1.
           intro Hin;apply Hnot,Hincl2,Hin.
        -- intros q b [Heq|Hin].
           ++ inversion Heq;subst q b;eapply state_leb_trans;[exact Hcover1|apply Hle2].
           ++ apply Hcover2,Hin.
Qed.

Lemma points_in_solver c p : In p (points c) -> PMap.mem (point_key p) (solver_points c)=true.
Proof. intro H;unfold solver_points;apply index_points_mem,in_app_iff;left;exact H. Qed.

Lemma instruction_target_in_solver c p i q : fetch p c=Some i -> In q (instruction_targets i) ->
  PMap.mem (point_key q) (solver_points c)=true.
Proof.
  intros Hfetch Hq;unfold solver_points;apply index_points_mem,in_app_iff;right;apply in_flat_map.
  exists (p,i);split;[eapply fetch_binding_in;exact Hfetch|exact Hq].
Qed.

Lemma successors_target_in_solver w c p a q b :
  In (q,b) (successors w c p a) -> PMap.mem (point_key q) (solver_points c)=true.
Proof.
  unfold successors;destruct (fetch p c) as [i|] eqn:Hi;[|contradiction].
  destruct i as [x e next|x e next|next|e yes no|e];intro Hin.
  - destruct Hin as [Heq|H];[inversion Heq;subst q;eapply instruction_target_in_solver;[exact Hi|left;reflexivity]|contradiction].
  - destruct Hin as [Heq|H];[inversion Heq;subst q;eapply instruction_target_in_solver;[exact Hi|left;reflexivity]|contradiction].
  - destruct Hin as [Heq|H];[inversion Heq;subst q;eapply instruction_target_in_solver;[exact Hi|left;reflexivity]|contradiction].
  - destruct Hin as [Heq|[Heq|H]];try contradiction;inversion Heq;subst q;
      eapply instruction_target_in_solver;[exact Hi|left;reflexivity|exact Hi|right;left;reflexivity].
  - apply in_map_iff in Hin as [edge [Heq Hdest]]. inversion Heq; subst q.
    apply points_in_solver, (@jump_destinations_in c e).
    exact (in_map fst _ _ Hdest).
Qed.

Lemma successors_bottom w c p q b : In (q,b) (successors w c p None) -> b=None.
Proof.
  unfold successors;destruct (fetch p c) as [i|];[|contradiction];destruct i;intro Hin.
  - destruct Hin as [Heq|H];[inversion Heq;reflexivity|contradiction].
  - destruct Hin as [Heq|H];[inversion Heq;reflexivity|contradiction].
  - destruct Hin as [Heq|H];[inversion Heq;reflexivity|contradiction].
  - destruct Hin as [Heq|[Heq|H]];try contradiction;inversion Heq;reflexivity.
  - apply in_map_iff in Hin as [[q' [l|]] [Heq _]]; inversion Heq; subst;
      destruct e, q; reflexivity.
Qed.

Lemma edge_closed_monotone w c i j p : edge_closed w c i p -> invariant_le i j ->
  lookup_state j p=lookup_state i p -> edge_closed w c j p.
Proof.
  intros Hclosed Hle Hframe q b Hin;rewrite Hframe in Hin.
  eapply state_leb_trans;[eapply Hclosed;exact Hin|apply Hle].
Qed.

Lemma closed_except_preserved w c exception s next : closed_except w c exception s ->
  invariant_le (current s) (current next) ->
  incl (queue_members(waiting s)) (queue_members(waiting next)) ->
  (forall p, ~In p (queue_members(waiting next)) -> lookup_state (current next) p=lookup_state (current s) p) ->
  closed_except w c exception next.
Proof.
  intros Hclosed Hle Hincl Hframe p Hp;destruct (point_eq_dec p exception) as [Heq|Hne];[left;exact Heq|right].
  destruct (in_dec point_eq_dec p (queue_members(waiting next))) as [Hin|Hnot];[left;exact Hin|right].
  destruct (Hclosed p Hp) as [Heq|[Hin|Hstable]];[contradiction|exfalso;apply Hnot,Hincl,Hin|].
  eapply edge_closed_monotone;[exact Hstable|exact Hle|apply Hframe,Hnot].
Qed.

Theorem process_correct w c ts vars delay cfg entry s p q : code_scoped c vars -> work_valid vars s ->
  work_correct w c entry vars s -> dequeue (waiting s)=Some(p,q) ->
  work_correct w c entry vars
    (process w c ts vars (solver_points c) delay cfg p (rewait s q)).
Proof.
  intros Hcode Hvalid [Hqueue [Hinitial Hclosed]] Hpop.
  set (base:=rewait s q).
  assert (Hbase:work_valid vars base) by exact Hvalid.
  assert (Hqbase:queue_ok(waiting base)) by (eapply dequeue_ok;[exact Hqueue|exact Hpop]).
  assert (Hinputs:forall r b, In (r,b) (successors w c p (lookup_state (current base) p)) ->
    state_valid vars b /\ PMap.mem (point_key r) (solver_points c)=true).
  { intros r b Hin;split;[eapply successors_valid;[exact Hcode|apply Hbase|exact Hin]|
      eapply successors_target_in_solver;exact Hin]. }
  destruct (@fold_contribute_correct ts vars (solver_points c) delay cfg p
    (successors w c p (lookup_state (current base) p)) base Hbase Hqbase Hinputs)
    as [Hqnext [Hle [Hincl [Hframe Hcovered]]]].
  fold (process w c ts vars (solver_points c) delay cfg p base) in Hqnext,Hle,Hincl,Hframe,Hcovered.
  split;[exact Hqnext|split].
  - eapply state_leb_trans;[exact Hinitial|apply Hle].
  - intros r Hr;destruct (in_dec point_eq_dec r
      (queue_members(waiting(process w c ts vars (solver_points c) delay cfg p base)))) as [Hin|Hnot];[left;exact Hin|right].
    destruct (point_eq_dec r p) as [->|Hne].
    + intros dest b Hb;rewrite (Hframe p Hnot) in Hb;apply Hcovered,Hb.
    + destruct (Hclosed r Hr) as [Hqueued|Hstable].
      * rewrite (@dequeue_members (waiting s) p q Hpop) in Hqueued.
        destruct Hqueued as [Heq|Hqueued];[congruence|]. exfalso;apply Hnot,Hincl,Hqueued.
      * eapply edge_closed_monotone;[exact Hstable|exact Hle|apply Hframe,Hnot].
Qed.

Theorem start_correct w c entry vars : work_correct w c entry vars (start entry vars).
Proof.
  split;[apply enqueue_ok,empty_queue_ok|split].
  - cbn [start current];rewrite lookup_put_same;apply state_leb_refl.
  - intros p Hp;destruct (point_eq_dec p entry) as [->|Hne].
    + left;apply enqueue_contains,empty_queue_ok.
    + right;intros q b Hin;cbn [start current] in Hin.
      rewrite lookup_put_other in Hin by exact Hne;unfold lookup_state in Hin;rewrite PF.empty_o in Hin.
      apply successors_bottom in Hin;subst b;reflexivity.
Qed.

Theorem solve_correct w c entry vars delay cfg (Hcode : code_scoped c vars) :
  check_invariant w c entry vars
    (current(@solve w c delay cfg vars Hcode (start entry vars) (start_valid entry vars)))=true.
Proof.
  set (result:=@solve w c delay cfg vars Hcode (start entry vars) (start_valid entry vars)).
  assert (Hcorrect:work_correct w c entry vars result).
  { unfold result,solve;apply solve_loop_preserves.
    - intros s p q Hvalid Hpop Hgood;eapply process_correct;eassumption.
    - apply start_correct. }
  assert (Hstop:dequeue(waiting result)=None) by (unfold result;apply solve_stabilizes).
  pose proof (@dequeue_empty_members (waiting result) Hstop) as Hempty.
  destruct Hcorrect as [Hq [Hinitial Hclosed]].
  unfold check_invariant;apply Bool.andb_true_iff;split;[exact Hinitial|].
  apply forallb_forall;intros p Hp;apply forallb_forall;intros [q b] Hb;cbn [fst snd].
  destruct (Hclosed p Hp) as [Hpending|Hstable];[rewrite Hempty in Hpending;contradiction|apply Hstable,Hb].
Qed.
