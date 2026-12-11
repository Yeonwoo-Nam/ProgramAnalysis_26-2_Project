From DAnalyzer.Common Require Import LinearTerms.
From DAnalyzer.Project3.Executable Require Export Backward.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

Record affine := Affine { affine_const : Z; affine_terms : Terms }.

Definition affine_var x := Affine 0 [(x,1)].

Definition affine_add a b :=
  Affine (affine_const a + affine_const b) (merge_terms (affine_terms a) (affine_terms b)).

Definition affine_scale k a :=
  Affine (k * affine_const a) (scale_terms k (affine_terms a)).

Definition affine_binary op a b :=
  match op with
  | Syntax.Add => Some (affine_add a b)
  | Syntax.Sub => Some (affine_add a (affine_scale (-1) b))
  | Syntax.Mul =>
      match affine_terms a, affine_terms b with
      | [], _ => Some (affine_scale (affine_const a) b)
      | _, [] => Some (affine_scale (affine_const b) a)
      | _, _ => None
      end
  | _ => None
  end.

Fixpoint linearize e : option affine :=
  match e with
  | Lit k => Some (Affine k [])
  | Var x => Some (affine_var x)
  | Pos e => linearize e
  | Neg e => option_map (affine_scale (-1)) (linearize e)
  | Binary op e f =>
      match linearize e, linearize f with
      | Some a, Some b => affine_binary op a b
      | _, _ => None
      end
  | _ => None
  end.

(* Extend integer reads by zero for the proof. This does not change the value
   of any successfully evaluated integer expression in the affine fragment. *)
Definition integer_at (m : memory) x :=
  match m x with Some (Int z) => z | _ => 0 end.

Definition affine_value m f :=
  affine_const f + linear_sum (integer_at m) (affine_terms f).

Definition affine_cell a x :=
  let c := get (env a) x in
  let n := vs (numbers c) in
  if definitely_integer c then n else sjoin n (sconst 0).

Fixpoint independent_terms a ts :=
  match ts with
  | [] => sconst 0
  | (x,k)::ts => sadd (smul (sconst k) (affine_cell a x)) (independent_terms a ts)
  end.

(* When a normalized form is a multiple of a stored pair, retain that
   relation instead of combining the two cells independently. *)
Definition estimate_terms a ts :=
  match ts with
  | [(x,k);(y,j)] =>
      if definitely_integer (get (env a) x) && definitely_integer (get (env a) y) then
        let d := get_pair (relational a) x y in
        if Z.eqb k j then smul (sconst k) (sum_info d)
        else if Z.eqb k (-j) then smul (sconst k) (diff_info d)
        else independent_terms a ts
      else independent_terms a ts
  | _ => independent_terms a ts
  end.

Definition estimate_affine a f := sadd (sconst (affine_const f)) (estimate_terms a (affine_terms f)).

Definition substitute target f x := if string_dec x target then f else affine_var x.

Definition substituted_pair a target f x y :=
  let p := substitute target f x in let q := substitute target f y in
  PairInfo (estimate_affine a (affine_add p q))
           (estimate_affine a (affine_add p (affine_scale (-1) q))).

Lemma affine_add_value m a b :
  affine_value m (affine_add a b) = affine_value m a + affine_value m b.
Proof. unfold affine_value, affine_add; cbn. rewrite merge_terms_sum. ring. Qed.

Lemma affine_scale_value m k a : affine_value m (affine_scale k a) = k * affine_value m a.
Proof. unfold affine_value, affine_scale; cbn. rewrite scale_terms_sum. ring. Qed.

Lemma affine_var_value m x : affine_value m (affine_var x) = integer_at m x.
Proof. change (0 + (1 * integer_at m x + 0) = integer_at m x). ring. Qed.

Lemma affine_binary_value w m op a b f :
  exact_integers w = true -> affine_binary op a b = Some f ->
  affine_value m f = binary w op (affine_value m a) (affine_value m b).
Proof.
  intros Hw H. destruct op; cbn [affine_binary] in H; try discriminate.
  - injection H as <-. cbn [binary]. unfold wrap. rewrite Hw. apply affine_add_value.
  - injection H as <-. cbn [binary]. unfold wrap. rewrite Hw, affine_add_value, affine_scale_value. ring.
  - destruct (affine_terms a) eqn:Ha, (affine_terms b) eqn:Hb; try discriminate;
      injection H as <-; cbn [binary]; unfold wrap; rewrite Hw, affine_scale_value;
      unfold affine_value; rewrite ?Ha, ?Hb; cbn [linear_sum]; ring.
Qed.

Lemma linearize_value w m e v :
  exact_integers w = true -> eval w m e v -> forall n f,
  v = Int n -> linearize e = Some f -> affine_value m f = n.
Proof.
  intros Hw He. induction He; intros n f Hn Hf; inversion Hn; subst;
    cbn [linearize] in Hf; try discriminate.
  - injection Hf as <-. change (n + 0 = n). ring.
  - injection Hf as <-. rewrite affine_var_value. unfold integer_at. now rewrite H.
  - destruct (linearize a) as [g|] eqn:Hg; [|discriminate].
    injection Hf as <-. rewrite affine_scale_value, (IHHe _ g eq_refl eq_refl).
    unfold wrap. rewrite Hw. ring.
  - eapply IHHe; [reflexivity|exact Hf].
  - destruct (linearize a) as [g|] eqn:Hg, (linearize b) as [h|] eqn:Hh; try discriminate.
    rewrite (@affine_binary_value w m op g h f Hw Hf).
    rewrite (IHHe1 _ g eq_refl eq_refl), (IHHe2 _ h eq_refl eq_refl). reflexivity.
Qed.

Lemma definitely_integer_at a m x :
  cells_mem (env a) m -> definitely_integer (get (env a) x) = true ->
  m x = Some (Int (integer_at m x)).
Proof.
  intros H Hd. specialize (H x). unfold definitely_integer in Hd.
  apply Bool.andb_true_iff in Hd as [Hu Hl]. apply Bool.negb_true_iff in Hu.
  unfold integer_at. destruct (m x) as [[z|y]|]; [reflexivity| |].
  - cbn [cell_mem] in H. destruct (locations (get (env a) x)); [contradiction|discriminate].
  - cbn [cell_mem] in H. congruence.
Qed.

Lemma affine_cell_sound a m x : cells_mem (env a) m ->
  smem (affine_cell a x) (integer_at m x).
Proof.
  intro H. specialize (H x) as Hx. unfold affine_cell, integer_at.
  destruct (definitely_integer (get (env a) x)) eqn:Hd, (m x) as [[z|y]|] eqn:Hx';
    try (pose proof (@definitely_integer_at a m x H Hd) as Hi; rewrite Hx' in Hi; discriminate).
  - exact (proj2 Hx).
  - apply sjoin_sound. left. exact (proj2 Hx).
  - apply sjoin_sound. right. apply sconst_sound.
  - apply sjoin_sound. right. apply sconst_sound.
Qed.

Lemma independent_terms_sound a m ts : cells_mem (env a) m ->
  smem (independent_terms a ts) (linear_sum (integer_at m) ts).
Proof.
  intro H. induction ts as [|[x k] ts IH]; cbn [independent_terms linear_sum].
  - apply sconst_sound.
  - apply sadd_sound; [|exact IH].
    apply smul_sound; [apply sconst_sound|apply affine_cell_sound, H].
Qed.

Lemma estimate_terms_sound a m ts : represents a m ->
  smem (estimate_terms a ts) (linear_sum (integer_at m) ts).
Proof.
  intro H. destruct ts as [|[x k] [|[y j] [|t ts]]];
    try (apply independent_terms_sound; exact (proj1 H)).
  cbn [estimate_terms].
  destruct (_ && _) eqn:Hd; [|apply independent_terms_sound, (proj1 H)].
  apply Bool.andb_true_iff in Hd as [Hx Hy].
  pose proof (proj2 H x y _ _ (@definitely_integer_at a m x (proj1 H) Hx)
    (@definitely_integer_at a m y (proj1 H) Hy)) as [Hsum Hdiff].
  destruct (Z.eqb_spec k j) as [->|Hne].
  - cbn [linear_sum].
    replace (j * integer_at m x + (j * integer_at m y + 0))
      with (j * (integer_at m x + integer_at m y)) by ring.
    exact (smul_sound (sconst_sound j) Hsum).
  - destruct (Z.eqb_spec k (-j)) as [->|Hdiff'].
    + cbn [linear_sum].
      replace (-j * integer_at m x + (j * integer_at m y + 0))
        with (-j * (integer_at m x - integer_at m y)) by ring.
      exact (smul_sound (sconst_sound (-j)) Hdiff).
    + apply independent_terms_sound, (proj1 H).
Qed.

Lemma estimate_affine_sound a m f : represents a m ->
  smem (estimate_affine a f) (affine_value m f).
Proof.
  intro H. apply sadd_sound; [apply sconst_sound|apply estimate_terms_sound, H].
Qed.

Lemma substitute_value w m target e v f x u :
  exact_integers w = true -> eval w m e v -> linearize e = Some f ->
  update m target v x = Some (Int u) ->
  affine_value m (substitute target f x) = u.
Proof.
  intros Hw He Hf Hx. unfold substitute. destruct (string_dec x target) as [->|Hne].
  - rewrite update_same in Hx. injection Hx as ->. eapply linearize_value; eauto.
  - rewrite update_other in Hx by exact Hne. rewrite affine_var_value.
    unfold integer_at. now rewrite Hx.
Qed.

Lemma substituted_pair_sound w a m target e v f x y u t :
  exact_integers w = true -> represents a m -> eval w m e v ->
  linearize e = Some f ->
  update m target v x = Some (Int u) -> update m target v y = Some (Int t) ->
  pair_mem (substituted_pair a target f x y) u t.
Proof.
  intros Hw Ha He Hf Hx Hy.
  pose proof (@substitute_value w m target e v f x u Hw He Hf Hx) as Hpx.
  pose proof (@substitute_value w m target e v f y t Hw He Hf Hy) as Hpy.
  split; cbn [substituted_pair sum_info diff_info].
  - pose proof (estimate_affine_sound (affine_add (substitute target f x) (substitute target f y)) Ha) as H.
    now rewrite affine_add_value, Hpx, Hpy in H.
  - pose proof (estimate_affine_sound (affine_add (substitute target f x)
      (affine_scale (-1) (substitute target f y))) Ha) as H.
    rewrite affine_add_value, affine_scale_value, Hpx, Hpy in H.
    replace (u-t) with (u + -1*t) by ring. exact H.
Qed.
