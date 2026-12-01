(* Project 1/2 arbitrary-set abstraction, separate from executable arithmetic. *)
From DAnalyzer.Project12.Watermark Require Export ResidueSet.
From DAnalyzer.Common Require Export Residues.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

Module RSpec := ResidueSetSpec.
Definition residues_alpha X := SplitResidues
  (RSpec.residues_alpha modulus_left X) (RSpec.residues_alpha modulus_right X).

Lemma residues_alpha_exact X z : rmem (residues_alpha X) z <->
  (exists u, X u /\ u mod modulus_left=z mod modulus_left) /\
  (exists v, X v /\ v mod modulus_right=z mod modulus_right).
Proof.
  unfold rmem,residues_alpha; cbn [rleft rright].
  rewrite !RSpec.residues_alpha_exact by reflexivity. reflexivity.
Qed.
Lemma residues_covers X z : X z -> rmem (residues_alpha X) z.
Proof. intro Hz. apply residues_alpha_exact. split; exists z; auto. Qed.
Lemma residues_galois X R : residues_le (residues_alpha X) R <-> subset X (rmem R).
Proof.
  unfold residues_le,residues_alpha; cbn [rleft rright].
  rewrite !RSpec.residues_galois by reflexivity. unfold subset,rmem. firstorder.
Qed.
Definition residues_join (X : set Residues) := SplitResidues
  (RSpec.residues_alpha modulus_left (fun z => exists R, X R /\ RS.rmem modulus_left (rleft R) z))
  (RSpec.residues_alpha modulus_right (fun z => exists R, X R /\ RS.rmem modulus_right (rright R) z)).
Lemma residues_join_upper X R : X R -> residues_le R (residues_join X).
Proof.
  intro HR. split; intros z Hz; apply RSpec.residues_alpha_exact; try reflexivity;
    exists z; split; [exists R; auto|reflexivity|exists R; auto|reflexivity].
Qed.
Lemma residues_join_least X R : (forall S, X S -> residues_le S R) -> residues_le (residues_join X) R.
Proof.
  intro H. split; apply RSpec.residues_galois; try reflexivity;
    intros z [S [HS Hz]]; [apply (proj1 (H S HS)),Hz|apply (proj2 (H S HS)),Hz].
Qed.
