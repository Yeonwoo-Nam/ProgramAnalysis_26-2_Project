From Stdlib Require Import ZArith Bool.
Open Scope Z_scope.

Definition input_lower : Z := 124.
Definition input_upper : Z := 260523.

Definition input_range z := input_lower <= z <= input_upper.

Definition inputb z := Z.leb input_lower z && Z.leb z input_upper.

Lemma inputb_spec z : inputb z = true <-> input_range z.
Proof. unfold inputb, input_range. now rewrite Bool.andb_true_iff, !Z.leb_le. Qed.
