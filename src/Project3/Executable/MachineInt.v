From Stdlib Require Import Sint63 ZArith Bool Lia.
Open Scope Z_scope.

Definition checked_add (x y : int) : option int :=
  if (if 0 <=? y then x <=? Sint63.max_int - y else Sint63.min_int - y <=? x)%sint63
  then Some (x + y)%sint63 else None.

Definition checked_sub (x y : int) : option int :=
  if (if 0 <=? y then Sint63.min_int + y <=? x else x <=? Sint63.max_int + y)%sint63
  then Some (x - y)%sint63 else None.

(* Products of two integers in this range fit in a signed 63-bit word. *)
Definition small_factor (x : int) : bool :=
  ((-2147483647) <=? x)%sint63 && (x <=? 2147483647)%sint63.

Definition checked_mul (x y : int) : option int :=
  if small_factor x && small_factor y then Some (x * y)%sint63 else None.

Lemma signed_le x y : (x <=? y)%sint63 = true -> Sint63.to_Z x <= Sint63.to_Z y.
Proof. apply Sint63.leb_spec. Qed.

Lemma negative_of_check y : (0 <=? y)%sint63 = false -> Sint63.to_Z y < 0.
Proof.
  intros Hy. apply Z.nle_gt. intros H.
  assert ((0 <=? y)%sint63 = true) as Hcheck.
  { apply Sint63.leb_spec. now rewrite Sint63.to_Z_0. }
  congruence.
Qed.

Lemma checked_add_exact x y r : checked_add x y = Some r ->
  Sint63.to_Z r = Sint63.to_Z x + Sint63.to_Z y.
Proof.
  unfold checked_add.
  pose proof (Sint63.to_Z_bounded x).
  pose proof (Sint63.to_Z_bounded y).
  destruct (0 <=? y)%sint63 eqn:Hy.
  - apply signed_le in Hy. rewrite Sint63.to_Z_0 in Hy.
    destruct (x <=? Sint63.max_int - y)%sint63 eqn:Hx; [|discriminate].
    apply signed_le in Hx.
    rewrite Sint63.to_Z_sub in Hx by (rewrite Sint63.to_Z_min, Sint63.to_Z_max in *; lia).
    intros [= <-]. apply Sint63.to_Z_add. lia.
  - apply negative_of_check in Hy.
    destruct (Sint63.min_int - y <=? x)%sint63 eqn:Hx; [|discriminate].
    apply signed_le in Hx.
    rewrite Sint63.to_Z_sub in Hx by (rewrite Sint63.to_Z_min, Sint63.to_Z_max in *; lia).
    intros [= <-]. apply Sint63.to_Z_add. lia.
Qed.

Lemma checked_sub_exact x y r : checked_sub x y = Some r ->
  Sint63.to_Z r = Sint63.to_Z x - Sint63.to_Z y.
Proof.
  unfold checked_sub.
  pose proof (Sint63.to_Z_bounded x).
  pose proof (Sint63.to_Z_bounded y).
  destruct (0 <=? y)%sint63 eqn:Hy.
  - apply signed_le in Hy. rewrite Sint63.to_Z_0 in Hy.
    destruct (Sint63.min_int + y <=? x)%sint63 eqn:Hx; [|discriminate].
    apply signed_le in Hx.
    rewrite Sint63.to_Z_add in Hx by (rewrite Sint63.to_Z_min, Sint63.to_Z_max in *; lia).
    intros [= <-]. apply Sint63.to_Z_sub. lia.
  - apply negative_of_check in Hy.
    destruct (x <=? Sint63.max_int + y)%sint63 eqn:Hx; [|discriminate].
    apply signed_le in Hx.
    rewrite Sint63.to_Z_add in Hx by (rewrite Sint63.to_Z_min, Sint63.to_Z_max in *; lia).
    intros [= <-]. apply Sint63.to_Z_sub. lia.
Qed.

Lemma small_factor_spec x : small_factor x = true ->
  -2147483647 <= Sint63.to_Z x <= 2147483647.
Proof.
  unfold small_factor. rewrite Bool.andb_true_iff, !Sint63.leb_spec. exact (fun H => H).
Qed.

Lemma checked_mul_exact x y r : checked_mul x y = Some r ->
  Sint63.to_Z r = Sint63.to_Z x * Sint63.to_Z y.
Proof.
  unfold checked_mul. destruct (small_factor x && small_factor y) eqn:H; [|discriminate].
  apply Bool.andb_true_iff in H as [Hx Hy].
  apply small_factor_spec in Hx, Hy.
  intros [= <-]. apply Sint63.to_Z_mul.
  change (-4611686018427387904 <= Sint63.to_Z x * Sint63.to_Z y <= 4611686018427387903).
  nia.
Qed.
