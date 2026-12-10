From DAnalyzer.Project3.Executable Require Export Filter.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition divide_interval k i := match i with
| IEmpty => IEmpty
| IRange l u => IRange (option_map (fun z => -((-z)/k)) l) (option_map (fun z => z/k) u) end.

Definition inverse_scale k i := if Z.ltb 0 k then divide_interval k i else
  if Z.ltb k 0 then divide_interval (-k) (ineg i) else itop.

Definition join_memories default xs := match fold_right Memory.join None xs with Some a => a | None => default end.

Definition backward_deref a p i := join_memories a
  (map (fun x => normalize (restrict_var (refine_cell a p (address x)) x i)) (locations(get(env a)p))).

Definition safe_numeric w n := ileb (fi(vs n)) (word_interval w).

Fixpoint backward w e j a := match e with
| Var x => restrict_var a x j
| Deref p => backward_deref a p j
| Pos e => backward w e j a
| Neg e => let n:=numbers(evaluate w (env a) e) in
    if safe_numeric w (Scalar.neg n) then backward w e (ineg j) a else a
| Binary op e f =>
    let x:=numbers(evaluate w (env a) e) in let y:=numbers(evaluate w (env a) f) in
    match op with
    | Syntax.Add => if safe_numeric w (Scalar.add x y) then
        backward w f (iadd j (ineg(fi(vs x))))
          (backward w e (iadd j (ineg(fi(vs y)))) a) else a
    | Syntax.Sub => if safe_numeric w (Scalar.add x (Scalar.neg y)) then
        backward w f (iadd (fi(vs x)) (ineg j))
          (backward w e (iadd j (fi(vs y))) a) else a
    | Syntax.Mul => if safe_numeric w (Scalar.mul x y) then
        match Scalar.single x with
        | Some k => backward w f (inverse_scale k j) a
        | None => match Scalar.single y with Some k => backward w e (inverse_scale k j) a | None => a end
        end else a
    | _ => a end
| _ => a end.

Definition simple_operand e := match e with Var _ | Lit _ => true | _ => false end.

Definition backward_guard w e b a := match e with
| Binary op e f => if simple_operand e && simple_operand f then a else
    let x:=numbers(evaluate w (env a) e) in let y:=numbers(evaluate w (env a) f) in
    backward w f (projection (swap op) b (fi(vs x)))
      (backward w e (projection op b (fi(vs y))) a)
| _ => a end.

Definition contract a refined := if memory_leb refined a then refined else a.

Definition filter w e b a := match a with None => None | Some a =>
  match Filter.filter w e b (Some a) with
  | None => None
  | Some basic => normalize (contract a (reduce_relations (backward_guard w e b basic)))
  end end.

(* Lemmas and theorems. *)

Lemma divide_interval_sound k z i : 0<k -> imem i (k*z) -> imem (divide_interval k i) z.
Proof.
  intros Hk Hi. destruct i as [|[l|] [u|]];cbn [divide_interval imem option_map] in *;try contradiction;
    split;try exact I.
  all: try (assert (H:(- (k*z))/k <= (-l)/k) by (apply Z.div_le_mono;lia);
    replace (- (k*z)) with ((-z)*k) in H by ring;
    rewrite Z.div_mul in H by lia;lia).
  all: assert (H:(k*z)/k <= u/k) by (apply Z.div_le_mono;lia);
    replace (k*z) with (z*k) in H by ring;rewrite Z.div_mul in H by lia;exact H.
Qed.

Lemma inverse_scale_sound k i z : imem i (k*z) -> imem (inverse_scale k i) z.
Proof.
  intro H. unfold inverse_scale. destruct (Z.ltb_spec 0 k);[apply divide_interval_sound;assumption|].
  destruct (Z.ltb_spec k 0);[|split;exact I].
  apply divide_interval_sound;[lia|]. replace (-k*z) with (-(k*z)) by ring. apply ineg_sound,H.
Qed.

Lemma join_memories_sound default xs a m : In a xs -> gamma a m ->
  represents (join_memories default xs) m.
Proof.
  intros Hin Ha. assert (H:gamma (fold_right Memory.join None xs) m).
  { induction xs as [|b xs IH];cbn [In fold_right] in *;[contradiction|].
    destruct Hin as [He|Hin];[subst b;apply Memory.join_sound;left;exact Ha|].
    apply Memory.join_sound;right;apply IH,Hin. }
  unfold join_memories. destruct (fold_right Memory.join None xs);[exact H|contradiction].
Qed.

Lemma backward_deref_sound a m p x z i : represents a m -> m p=Some(Loc x) -> m x=Some(Int z) ->
  imem i z -> represents (backward_deref a p i) m.
Proof.
  intros Ha Hp Hx Hi. unfold backward_deref.
  eapply join_memories_sound with (a:=normalize (restrict_var (refine_cell a p (address x)) x i)).
  - apply in_map_iff. exists x;split;[reflexivity|]. pose proof(proj1 Ha p) as H;rewrite Hp in H;exact H.
  - apply normalize_sound. apply restrict_var_sound with (z:=z);[|exact Hx|exact Hi].
    apply refine_cell_sound;[exact Ha|]. rewrite Hp. left;reflexivity.
Qed.

Lemma safe_numeric_sound w n z : safe_numeric w n=true -> contains n z -> word w z.
Proof. intros H [_ [Hi _]]. apply word_interval_spec. eapply ileb_sound;[exact H|exact Hi]. Qed.

Theorem backward_sound w e : 0<=w -> forall a m z j, represents a m -> eval w m e (Int z) ->
  imem j z -> represents (backward w e j a) m.
Proof.
  intro Hw. induction e;intros a m z j Ha He Hj;cbn [backward];try exact Ha.
  - inversion He;subst. eapply restrict_var_sound;eauto.
  - inversion He;subst. eapply backward_deref_sound;eauto.
  - inversion He;subst. destruct (safe_numeric _ _) eqn:Hsafe;[|exact Ha].
    assert (Hn:contains (numbers(evaluate w (env a) e)) z0)
      by (exact (@evaluate_sound w (env a) m e (Int z0) Hw (proj1 Ha) ltac:(assumption))).
    assert (Hword:word w (-z0)) by (eapply safe_numeric_sound;[exact Hsafe|apply Scalar.neg_sound,Hn]).
    rewrite wrap_small in Hj by exact Hword. eapply IHe;try eassumption.
    replace z0 with (-(-z0)) by ring. apply ineg_sound,Hj.
  - inversion He;subst. eapply IHe;eauto.
  - inversion He;subst.
    assert (Hx:contains (numbers(evaluate w (env a) e1)) x)
      by (exact (@evaluate_sound w (env a) m e1 (Int x) Hw (proj1 Ha) ltac:(assumption))).
    assert (Hy:contains (numbers(evaluate w (env a) e2)) y)
      by (exact (@evaluate_sound w (env a) m e2 (Int y) Hw (proj1 Ha) ltac:(assumption))).
    destruct op;cbn [backward];try exact Ha.
    + destruct (safe_numeric _ _) eqn:Hsafe;[|exact Ha].
      assert (Hword:word w (x+y)) by (eapply safe_numeric_sound;[exact Hsafe|apply Scalar.add_sound;assumption]).
      cbn [binary] in Hj. rewrite wrap_small in Hj by exact Hword.
      eapply IHe2;[|eassumption|].
      * eapply IHe1;[exact Ha|eassumption|]. replace x with ((x+y)+ -y) by ring.
        apply iadd_sound;[exact Hj|apply ineg_sound;exact(proj1(proj2 Hy))].
      * replace y with ((x+y)+ -x) by ring. apply iadd_sound;[exact Hj|apply ineg_sound;exact(proj1(proj2 Hx))].
    + destruct (safe_numeric _ _) eqn:Hsafe;[|exact Ha].
      assert (Hword:word w (x-y)).
      { eapply safe_numeric_sound;[exact Hsafe|]. replace (x-y) with (x + -y) by ring.
        apply Scalar.add_sound;[exact Hx|apply Scalar.neg_sound,Hy]. }
      cbn [binary] in Hj. rewrite wrap_small in Hj by exact Hword.
      eapply IHe2;[|eassumption|].
      * eapply IHe1;[exact Ha|eassumption|]. replace x with ((x-y)+y) by ring.
        apply iadd_sound;[exact Hj|exact(proj1(proj2 Hy))].
      * replace y with (x + -(x-y)) by ring. apply iadd_sound;[exact(proj1(proj2 Hx))|apply ineg_sound,Hj].
    + destruct (safe_numeric _ _) eqn:Hsafe;[|exact Ha].
      assert (Hword:word w (x*y)) by (eapply safe_numeric_sound;[exact Hsafe|apply Scalar.mul_sound;assumption]).
      cbn [binary] in Hj. rewrite wrap_small in Hj by exact Hword.
      destruct (Scalar.single (numbers(evaluate w (env a) e1))) as [k|] eqn:Hlit.
      * assert (x=k) by (eapply Scalar.single_sound;eauto). subst x.
        eapply IHe2;[exact Ha|eassumption|apply inverse_scale_sound,Hj].
      * destruct (Scalar.single (numbers(evaluate w (env a) e2))) as [k|] eqn:Hlit';[|exact Ha].
        assert (y=k) by (eapply Scalar.single_sound;eauto). subst y.
        eapply IHe1;[exact Ha|eassumption|]. apply inverse_scale_sound. rewrite Z.mul_comm;exact Hj.
Qed.

Lemma backward_guard_sound w e b a m z : 0<=w -> represents a m -> eval w m e (Int z) -> truth b z ->
  represents (backward_guard w e b a) m.
Proof.
  intros Hw Ha He Ht. destruct e;cbn [backward_guard];try exact Ha.
  destruct (_ && _);[exact Ha|]. inversion He;subst.
  assert (Hx:contains (numbers(evaluate w (env a) e1)) x)
    by (exact (@evaluate_sound w (env a) m e1 (Int x) Hw (proj1 Ha) ltac:(assumption))).
  assert (Hy:contains (numbers(evaluate w (env a) e2)) y)
    by (exact (@evaluate_sound w (env a) m e2 (Int y) Hw (proj1 Ha) ltac:(assumption))).
  eapply backward_sound;[exact Hw| |eassumption|].
  - eapply backward_sound;[exact Hw|exact Ha|eassumption|].
    eapply projection_sound;[exact(proj1(proj2 Hy))|exact Ht].
  - eapply projection_right_sound;[exact(proj1(proj2 Hx))|exact Ht].
Qed.

Lemma contract_sound a refined m : represents a m -> represents refined m -> represents (contract a refined) m.
Proof. unfold contract;destruct (memory_leb _ _);tauto. Qed.

Lemma contract_reductive a refined m : represents (contract a refined) m -> represents a m.
Proof.
  unfold contract;destruct (memory_leb _ _) eqn:H;[|tauto].
  intro Hr. eapply (@Memory.leb_sound (Some refined) (Some a));[exact H|exact Hr].
Qed.

Theorem filter_sound w e b a m z : 0<=w -> gamma a m -> eval w m e (Int z) -> truth b z ->
  gamma (filter w e b a) m.
Proof.
  intros Hw Ha He Ht. destruct a as [a|];[|contradiction].
  pose proof (@Filter.filter_sound w e b (Some a) m z Hw Ha He Ht) as Hb.
  unfold filter. destruct (Filter.filter w e b (Some a)) as [basic|];[|contradiction].
  apply normalize_sound,contract_sound;[exact Ha|].
  apply reduce_relations_sound. eapply backward_guard_sound;eauto.
Qed.

Theorem filter_reductive w e b a m : gamma (filter w e b a) m -> gamma a m.
Proof.
  unfold filter;destruct a as [a|];[|tauto].
  destruct (Filter.filter w e b (Some a)) as [basic|];[|cbn [gamma];tauto].
  unfold normalize. destruct (s_forall _ _);[|cbn [gamma];tauto]. apply contract_reductive.
Qed.
