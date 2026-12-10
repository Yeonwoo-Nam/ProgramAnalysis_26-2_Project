From DAnalyzer.Project3.Executable Require Export Watermarks NarrowingWorklist.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Inductive reason := InvalidProgram.

Inductive result := Unknown (why : reason) |
  Checked (certificate : invariant) (marks : list candidate) (changes widened : N).

Definition abstract_filter := Backward.filter.

Inductive narrowing_mode := AlwaysNarrow | NeverNarrow | NarrowIfMaybe.

Definition analyze_code w delay cfg mode c entry vars (Hcode : code_scoped c vars) :=
    let s:=@solve w c delay cfg vars Hcode (start entry vars) (start_valid entry vars) in
    let i:=current s in
    let finish j:=Checked j (candidates j) (updates s) (widenings s) in
    match mode with
    | AlwaysNarrow => finish (narrow w c entry vars i)
    | NeverNarrow => finish i
    | NarrowIfMaybe =>
        if has_candidate i then finish (narrow w c entry vars i)
        else Checked i [] (updates s) (widenings s)
    end.

Definition analyze_with w delay cfg mode program :=
  if validate w program then
    @analyze_code w delay cfg mode (compile program End) (Normal (label program))
      (variables program) (compile_scoped program End)
  else Unknown InvalidProgram.

Definition analyze w delay cfg (use_narrow : bool) program :=
  analyze_with w delay cfg (if use_narrow then AlwaysNarrow else NeverNarrow) program.

Definition analyze4_with delay cfg mode program :=
  if validate exact_width program then
    @analyze_code exact_width delay cfg mode (compile4 program End) (Normal (label program))
      (variables program) (compile_scoped program End)
  else Unknown InvalidProgram.

(* Lemmas and theorems. *)

Lemma validated_width w p : validate w p=true -> 0<=w.
Proof.
  unfold validate,supported_width,exact_integers,exact_width.
  rewrite !Bool.andb_true_iff,!Bool.orb_true_iff.
  intros [[[Hw _] _] _]. destruct Hw as [H|[H|H]];apply Z.eqb_eq in H;lia.
Qed.

Lemma analyze_code_sound w delay cfg mode c entry vars (Hcode : code_scoped c vars)
    i marks changes widened :
  0<=w ->
  @analyze_code w delay cfg mode c entry vars Hcode=Checked i marks changes widened ->
  marks=candidates i /\
  forall p m, reachable w c entry (p,m) ->
    gamma (lookup_state i p) m.
Proof.
  unfold analyze_code; intros Hw H.
  pose proof (@solve_correct w c entry vars delay cfg Hcode) as Hcheck.
  assert (Hcover:covers_reachable w c entry
    (current(@solve w c delay cfg vars Hcode (start entry vars) (start_valid entry vars)))).
  { intros p m Hreach;eapply check_invariant_sound;[exact Hw|exact Hcheck|exact Hreach]. }
  destruct mode.
  - inversion H; subst. split; [reflexivity|now apply narrow_sound].
  - inversion H; subst. split; [reflexivity|exact Hcover].
  - destruct (has_candidate _) eqn:Hhas; inversion H; subst.
    + split; [reflexivity|now apply narrow_sound].
    + split; [symmetry; now apply has_candidate_false|exact Hcover].
Qed.

Theorem analyze_with_checked_sound w delay cfg mode program i marks changes widened :
  analyze_with w delay cfg mode program=Checked i marks changes widened ->
  marks=candidates i /\
  forall p m, reachable w (compile program End) (Normal(label program)) (p,m) ->
    gamma (lookup_state i p) m.
Proof.
  unfold analyze_with. destruct (validate w program) eqn:Hvalid; [|discriminate].
  apply analyze_code_sound. now apply validated_width in Hvalid.
Qed.

Theorem analyze_checked_sound w delay cfg use_narrow program i marks changes widened :
  analyze w delay cfg use_narrow program=Checked i marks changes widened ->
  marks=candidates i /\
  forall p m, reachable w (compile program End) (Normal(label program)) (p,m) ->
    gamma (lookup_state i p) m.
Proof. apply analyze_with_checked_sound. Qed.

(* The ascending worklist itself always produces an inductive certificate.
   Optional narrowing has a separate direct reachable-state coverage proof. *)
Theorem analyze_widening_inductive w delay cfg program i marks changes widened :
  analyze w delay cfg false program=Checked i marks changes widened ->
  check_invariant w (compile program End) (Normal(label program)) (variables program) i=true.
Proof.
  unfold analyze, analyze_with, analyze_code;destruct(validate w program);[|discriminate].
  intro H;inversion H;subst;apply solve_correct.
Qed.

Theorem analyze_with_absence_sound w delay cfg mode program i changes widened :
  analyze_with w delay cfg mode program=Checked i [] changes widened ->
  forall p m, reachable w (compile program End) (Normal(label program)) (p,m) ->
    ~P1 m /\ ~P2 m.
Proof.
  intro H. apply analyze_with_checked_sound in H. destruct H as [Hmarks Hsound].
  intros p m Hreach. eapply candidates_absent; [symmetry;exact Hmarks|apply Hsound,Hreach].
Qed.

Theorem analyze_absence_sound w delay cfg use_narrow program i changes widened :
  analyze w delay cfg use_narrow program=Checked i [] changes widened ->
  forall p m, reachable w (compile program End) (Normal(label program)) (p,m) ->
    ~P1 m /\ ~P2 m.
Proof. apply analyze_with_absence_sound. Qed.

Theorem analyze_valid_total w delay cfg use_narrow program : validate w program=true ->
  exists i marks changes widened, analyze w delay cfg use_narrow program=Checked i marks changes widened.
Proof. intro H;unfold analyze, analyze_with, analyze_code;rewrite H;destruct use_narrow;do 4 eexists;reflexivity. Qed.

Theorem analyze_unknown_iff_invalid w delay cfg use_narrow program :
  analyze w delay cfg use_narrow program=Unknown InvalidProgram <-> validate w program=false.
Proof. unfold analyze, analyze_with, analyze_code;destruct (validate w program),use_narrow;split;intro H;try discriminate;reflexivity. Qed.

Fixpoint no_address (x : string) (e : expr) : Prop := match e with
| Addr y => x<>y
| Neg a | Pos a => no_address x a
| Binary _ a b => no_address x a /\ no_address x b
| _ => True
end.

Definition instruction_no_address x i := match i with
| ISet _ e _ | IWrite _ e _ | ITest e _ _ | IJump e => no_address x e
| INop _ => True
end.

(* Literal-only assignments are represented by the table construction. The
   address restriction is a proof hypothesis on the original program. *)
Definition jump_addresses_safe program :=
  forall x values, variable_jump_literals (compile4 program End) (Var x)=Some values ->
  forall p i, fetch p (compile program End)=Some i -> instruction_no_address x i.

Lemma signed_literal_eval m e z v :
  signed_literal e=Some z -> eval exact_width m e v -> v=Int z.
Proof.
  intros Hlit He. revert z Hlit.
  induction He; intros k Hlit; cbn [signed_literal] in Hlit; try discriminate.
  - now inversion Hlit.
  - destruct (signed_literal a) as [n|] eqn:Ha; [|discriminate].
    specialize (IHHe n eq_refl). inversion IHHe; subst.
    now inversion Hlit.
  - exact (IHHe k Hlit).
Qed.

Lemma eval_no_address w m e v x :
  no_address x e -> (forall y, m y<>Some (Loc x)) -> eval w m e v -> v<>Loc x.
Proof.
  intros Haddr Hmem He E. subst v.
  inversion He; subst; cbn [no_address] in Haddr.
  - eapply Hmem; eassumption.
  - now apply Haddr.
  - eapply Hmem; eassumption.
Qed.

Lemma literal_register_invariant program x values :
  jump_addresses_safe program ->
  variable_jump_literals (compile4 program End) (Var x)=Some values ->
  forall p m, reachable exact_width (compile program End) (Normal (label program)) (p,m) ->
  (forall y, m y<>Some (Loc x)) /\ (forall z, m x=Some (Int z) -> In z values).
Proof.
  intros Hsafe Hlookup.
  assert (Hassigned:assigned_literals x (code_entries (compile program End)) []=Some values).
  { cbn [variable_jump_literals compile4 jump_literals] in Hlookup.
    destruct (JumpMap.find x (collect_jumps (compile program End))) as [[vs|]|] eqn:Hfind;
      try discriminate. inversion Hlookup; subst. eapply collect_jumps_valid; eassumption. }
  apply inductive_invariant with
    (I:=fun _ m => (forall y, m y<>Some (Loc x)) /\
      (forall z, m x=Some (Int z) -> In z values)).
  - split; discriminate.
  - intros p m p' m' [Hloc Hvals] Hstep. inversion Hstep; subst; try (split; assumption).
    all: match goal with Hfetch : fetch _ _ = Some _ |- _ =>
      pose proof (@Hsafe x values Hlookup _ _ Hfetch) as Haddr end;
      cbn [instruction_no_address] in Haddr.
    + split.
      * intros y. unfold update. destruct (string_dec y x0); [|apply Hloc].
        intro Heq. inversion Heq; subst. eapply eval_no_address; eauto.
      * intros z Hz. destruct (string_dec x x0) as [Heq|Hne].
        -- subst x0. rewrite update_same in Hz. inversion Hz; subst.
           match goal with Hfetch : fetch _ _ = Some _ |- _ =>
             destruct (@assigned_literals_cover x _ [] values _ _ _ Hassigned (fetch_binding_in _ _ Hfetch))
               as [k [Hlit Hk]] end.
           match goal with He : eval _ _ _ (Int z) |- _ =>
             pose proof (@signed_literal_eval _ _ k _ Hlit He) as Hvalue end.
           now inversion Hvalue; subst.
        -- rewrite update_other in Hz by exact Hne. now apply Hvals in Hz.
    + split.
      * intros t. unfold update. destruct (string_dec t y); [|apply Hloc].
        intro Heq. inversion Heq; subst. eapply eval_no_address; eauto.
      * intros z Hz. rewrite update_other in Hz; [now apply Hvals in Hz|].
        intro Heq. subst y. eapply Hloc; eassumption.
Qed.

Lemma compile4_reachable program s :
  jump_addresses_safe program ->
  reachable exact_width (compile program End) (Normal (label program)) s ->
  reachable exact_width (compile4 program End) (Normal (label program)) s.
Proof.
  intros Hsafe Hreach. induction Hreach as [|s t Hreach IH Hstep].
  - constructor.
  - eapply ReachStep; [exact IH|].
    inversion Hstep; subst.
    + eapply StepSet; eassumption.
    + eapply StepWrite; eassumption.
    + eapply StepNop; eassumption.
    + eapply StepTest; eassumption.
    + apply (@StepJump exact_width (compile4 program End) p e m z); try eassumption.
      unfold jump_allowed. destruct e; try exact I.
      destruct (variable_jump_literals (compile4 program End) (Var x)) as [values|] eqn:Hvals;
        [|exact I].
      apply (proj2 (@literal_register_invariant program x values Hsafe Hvals p m Hreach)).
      match goal with He : eval _ _ (Var _) _ |- _ => now inversion He end.
Qed.

Theorem analyze4_checked_sound delay cfg mode program i marks changes widened :
  jump_addresses_safe program ->
  analyze4_with delay cfg mode program=Checked i marks changes widened ->
  marks=candidates i /\
  forall p m, reachable exact_width (compile program End) (Normal(label program)) (p,m) ->
    gamma (lookup_state i p) m.
Proof.
  intros Hsafe. unfold analyze4_with. destruct (validate exact_width program); [|discriminate].
  intro H. apply analyze_code_sound in H; [|reflexivity].
  destruct H as [-> Hcover]. split; [reflexivity|].
  intros p m Hreach. apply Hcover, compile4_reachable; assumption.
Qed.

Theorem analyze4_absence_sound delay cfg mode program i changes widened :
  jump_addresses_safe program ->
  analyze4_with delay cfg mode program=Checked i [] changes widened ->
  forall p m, reachable exact_width (compile program End) (Normal(label program)) (p,m) ->
    ~P1 m /\ ~P2 m.
Proof.
  intros Hsafe H.
  destruct (@analyze4_checked_sound delay cfg mode program i [] changes widened Hsafe H)
    as [Hmarks Hcover].
  intros p m Hreach.
  exact (@candidates_absent i (eq_sym Hmarks) p m (Hcover p m Hreach)).
Qed.

Theorem analyze4_locations_sound delay cfg mode program i marks changes widened p m :
  jump_addresses_safe program ->
  analyze4_with delay cfg mode program=Checked i marks changes widened ->
  reachable exact_width (compile program End) (Normal(label program)) (p,m) ->
  (forall x z, m x=Some (Int z) -> z mod 260401=123 -> In (P1At p x) marks) /\
  (forall x y u v, x<>y -> m x=Some (Int u) -> m y=Some (Int v) -> u+v=123 ->
    In (P2At p x y) marks \/ In (P2At p y x) marks).
Proof.
  intros Hsafe Hchecked Hreachable.
  destruct (@analyze4_checked_sound delay cfg mode program i marks changes widened Hsafe Hchecked)
    as [-> Hcover].
  specialize (Hcover p m Hreachable).
  destruct (lookup_state i p) as [a|] eqn:Ha; [|contradiction].
  split.
  - intros x z Hx Hz. eapply candidate_at_point; [exact Ha|].
    eapply memory_p1_at; eassumption.
  - intros x y u v Hne Hx Hy Hsum. destruct (String.compare x y) eqn:Horder.
    + apply String.compare_eq_iff in Horder. contradiction.
    + left. eapply candidate_at_point; [exact Ha|]. eapply memory_p2_oriented; eassumption.
    + right. eapply candidate_at_point; [exact Ha|].
      eapply memory_p2_oriented; try eassumption; [lia|].
      now rewrite String.compare_antisym,Horder.
Qed.

(* Assumptions audit. *)

Print Assumptions analyze_checked_sound.

Print Assumptions analyze_absence_sound.

Print Assumptions analyze_with_absence_sound.
Print Assumptions analyze4_absence_sound.
Print Assumptions analyze4_locations_sound.
