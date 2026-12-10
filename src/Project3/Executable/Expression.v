From DAnalyzer.Project3.Executable Require Export Memory.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition dereference (a : cells) x := defined
  (fold_right cell_join impossible (map (get a) (locations (get a x)))).

Definition same_variable a b := match a,b with
| Var x,Var y => if string_dec x y then true else false | _,_ => false end.

Definition binary_alias w op e f a b :=
  if same_variable e f then match op with
  | Syntax.Add => wrapped w (Scalar.mul (constant 2) a)
  | Syntax.Sub | Syntax.Lt | Syntax.Gt | Syntax.Ne => constant 0
  | Syntax.Eq | Syntax.Le | Syntax.Ge => constant 1
  | Syntax.Mul => binary_num w op a b end
  else binary_num w op a b.

Fixpoint evaluate w (a : cells) e : cell := match e with
| Lit z => integer (constant z)
| Var x => defined (get a x)
| Addr x => address x
| Deref x => dereference a x
| Input => integer (input_numeric w)
| Neg e => integer (wrapped w (Scalar.neg (numbers (evaluate w a e))))
| Pos e => integer (numbers (evaluate w a e))
| Binary op e f =>
    let ae:=evaluate w a e in let af:=evaluate w a f in
    integer (binary_alias w op e f (numbers ae) (numbers af))
end.

(* Lemmas and theorems. *)

Lemma fold_join_sound xs c v : In c xs -> cell_mem c v ->
  cell_mem (fold_right cell_join impossible xs) v.
Proof.
  induction xs as [|a xs IH]; cbn [In fold_right]; [tauto|].
  intros [->|Hin] Hv; apply cell_join_sound; [left;exact Hv|right;apply IH;assumption].
Qed.

Lemma dereference_sound a m x y v : cells_mem a m -> m x=Some (Loc y) -> m y=Some v ->
  cell_mem (dereference a x) (Some v).
Proof.
  intros Hm Hx Hy. apply defined_sound.
  assert (Hin:In y (locations (get a x))).
  { specialize (Hm x). rewrite Hx in Hm. exact Hm. }
  assert (Hv:cell_mem (get a y) (Some v)) by (specialize (Hm y);rewrite Hy in Hm;exact Hm).
  eapply fold_join_sound; [apply in_map;exact Hin|exact Hv].
Qed.

Lemma same_variable_values w m a b x y : same_variable a b=true ->
  eval w m a (Int x) -> eval w m b (Int y) -> x=y.
Proof.
  destruct a,b; cbn [same_variable]; try discriminate.
  destruct (string_dec x0 x1); [subst|discriminate].
  intros _ Ha Hb. inversion Ha; inversion Hb; subst. congruence.
Qed.

Lemma binary_alias_sound w m op e f a b x y : 0<=w ->
  eval w m e (Int x) -> eval w m f (Int y) -> contains a x -> contains b y ->
  contains (binary_alias w op e f a b) (binary w op x y).
Proof.
  intros Hw He Hf Hx Hy. unfold binary_alias.
  destruct (same_variable e f) eqn:Hsame; [|apply binary_num_sound;assumption].
  assert (x=y) by (eapply same_variable_values;eauto). subst y.
  destruct op; cbn [binary]; rewrite ?Z.eqb_refl,?Z.ltb_irrefl,?Z.leb_refl;
    try apply vconst_sound.
  - replace (x+x) with (2*x) by ring.
    apply wrapped_sound; [exact Hw|]. apply Scalar.mul_sound; [apply vconst_sound|exact Hx].
  - replace (x-x) with 0 by ring. rewrite wrap_small.
    + apply vconst_sound.
    + unfold word,exact_width. destruct (Z.eq_dec w 0); [now left|right].
      pose proof (half_positive (w:=w) ltac:(lia)). lia.
  - exact (@binary_num_sound w Syntax.Mul a b x x Hw Hx Hy).
Qed.

Theorem evaluate_sound w a m e v : 0<=w -> cells_mem a m -> eval w m e v ->
  cell_mem (evaluate w a e) (Some v).
Proof.
  intros Hw Hm He. induction He; cbn [evaluate cell_mem integer numbers].
  - apply vconst_sound.
  - apply defined_sound. specialize (Hm x). rewrite H in Hm. exact Hm.
  - cbn [cell_mem address locations]. left;reflexivity.
  - eapply dereference_sound;eauto.
  - destruct H as [Hword Hinput].
    apply restrict_sound; [now apply word_top_sound|exact Hinput].
  - apply wrapped_sound; [exact Hw|]. apply Scalar.neg_sound. exact IHHe.
  - exact IHHe.
  - eapply binary_alias_sound; eauto.
Qed.
