From DAnalyzer.Project3.Executable Require Export Watermarks NarrowingWorklist.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Inductive reason := InvalidProgram.

Inductive result := Unknown (why : reason) |
  Checked (certificate : invariant) (marks : list candidate) (changes widened : N).

Definition abstract_filter := Backward.filter.

Definition analyze w delay cfg (use_narrow : bool) program :=
  if validate w program then
    let c:=compile program End in let entry:=Normal (label program) in
    let vars:=variables program in
    let s:=@solve w c delay cfg vars (compile_scoped program End) (start entry vars) (start_valid entry vars) in
    let i:=if use_narrow then narrow w c entry vars (current s) else current s in
    Checked i (candidates i) (updates s) (widenings s)
  else Unknown InvalidProgram.

(* Lemmas and theorems. *)

Lemma validated_width w p : validate w p=true -> 1<=w.
Proof.
  unfold validate,supported_width. rewrite !Bool.andb_true_iff,Bool.orb_true_iff.
  intros [[[Hw _] _] _]. destruct Hw as [H|H];apply Z.eqb_eq in H;lia.
Qed.

Theorem analyze_checked_sound w delay cfg use_narrow program i marks changes widened :
  analyze w delay cfg use_narrow program=Checked i marks changes widened ->
  marks=candidates i /\
  forall p m, reachable w (compile program End) (Normal(label program)) (p,m) ->
    gamma (lookup_state i p) m.
Proof.
  unfold analyze. destruct (validate w program) eqn:Hvalid; [|discriminate].
  intro H. inversion H;subst;clear H.
  assert (Hw:1<=w) by (eapply validated_width;eauto).
  pose proof (@solve_correct w (compile program End) (Normal(label program))
    (variables program) delay cfg (compile_scoped program End)) as Hcheck.
  split;[reflexivity|].
  assert (Hcover:covers_reachable w (compile program End) (Normal(label program))
    (current(@solve w (compile program End) delay cfg (variables program) (compile_scoped program End)
      (start (Normal(label program)) (variables program)) (start_valid (Normal(label program)) (variables program))))).
  { intros p m Hreach;eapply check_invariant_sound;[exact Hw|exact Hcheck|exact Hreach]. }
  destruct use_narrow;[apply narrow_sound|];assumption.
Qed.

(* The ascending worklist itself always produces an inductive certificate.
   Optional narrowing has a separate direct reachable-state coverage proof. *)
Theorem analyze_widening_inductive w delay cfg program i marks changes widened :
  analyze w delay cfg false program=Checked i marks changes widened ->
  check_invariant w (compile program End) (Normal(label program)) (variables program) i=true.
Proof.
  unfold analyze;destruct(validate w program);[|discriminate].
  intro H;inversion H;subst;apply solve_correct.
Qed.

Theorem analyze_absence_sound w delay cfg use_narrow program i changes widened :
  analyze w delay cfg use_narrow program=Checked i [] changes widened ->
  forall p m, reachable w (compile program End) (Normal(label program)) (p,m) ->
    ~P1 m /\ ~P2 m.
Proof.
  intro H. apply analyze_checked_sound in H. destruct H as [Hmarks Hsound].
  intros p m Hreach. eapply candidates_absent; [symmetry;exact Hmarks|apply Hsound,Hreach].
Qed.

Theorem analyze_valid_total w delay cfg use_narrow program : validate w program=true ->
  exists i marks changes widened, analyze w delay cfg use_narrow program=Checked i marks changes widened.
Proof. intro H;unfold analyze;rewrite H;do 4 eexists;reflexivity. Qed.

Theorem analyze_unknown_iff_invalid w delay cfg use_narrow program :
  analyze w delay cfg use_narrow program=Unknown InvalidProgram <-> validate w program=false.
Proof. unfold analyze;destruct (validate w program);split;intro H;try discriminate;reflexivity. Qed.

(* Assumptions audit. *)

Print Assumptions analyze_checked_sound.

Print Assumptions analyze_absence_sound.
