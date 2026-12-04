(* Project 1/2 predicate abstraction; executable residue operations are shared. *)
From Stdlib Require Import ClassicalEpsilon.
From DAnalyzer.Project12.Foundations Require Export Sets.
From DAnalyzer.Common Require Export ResidueSets.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

Module ResidueSetSpec.
Import ResidueSet.
Section Modulus.
Context (modulus : Z) (modulus_positive : 0 < modulus).
Definition residues_alpha (X : set Z) : Residues := RSet
  (filter (fun r => if excluded_middle_informative (exists z, X z /\ z mod modulus=r)
                   then true else false) (residue_elements modulus RAll)).

Lemma residues_alpha_exact X z : rmem modulus (residues_alpha X) z <->
  exists v, X v /\ v mod modulus=z mod modulus.
Proof.
  unfold residues_alpha,rmem. rewrite filter_In. split.
  - intros [Hrange H]. destruct (excluded_middle_informative _) as [Hex|Hno];[exact Hex|discriminate].
  - intro H. split.
    + apply residue_elements_spec; [exact modulus_positive|]. split;[apply Z.mod_pos_bound,modulus_positive|exact I].
    + destruct (excluded_middle_informative _) as [Hex|Hno];[reflexivity|contradiction].
Qed.

Lemma residues_galois X R : residues_le modulus (residues_alpha X) R <-> subset X (rmem modulus R).
Proof.
  split.
  - intros H z Hz. apply H,residues_alpha_exact. exists z;auto.
  - intros H z Hz. apply residues_alpha_exact in Hz. destruct Hz as [v [Hv He]].
    specialize (H v Hv). destruct R;[exact I|]. cbn in *. rewrite <-He. exact H.
Qed.

End Modulus.
End ResidueSetSpec.
