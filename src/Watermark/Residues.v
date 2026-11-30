From Stdlib Require Import List ZArith Lia Ring Bool.
From DAnalyzer.Watermark Require Export ResidueSet.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Independent residue sets modulo the two coprime factors of the watermark
   modulus. Executable arithmetic never enumerates modulo 260401. *)
Module RS := ResidueSet.
Definition modulus : Z := 260401.
Definition modulus_left : Z := 109.
Definition modulus_right : Z := 2389.
Lemma modulus_positive : 0 < modulus. Proof. reflexivity. Qed.
Lemma modulus_left_positive : 0 < modulus_left. Proof. reflexivity. Qed.
Lemma modulus_right_positive : 0 < modulus_right. Proof. reflexivity. Qed.
Lemma modulus_factors : modulus = modulus_left * modulus_right.
Proof. reflexivity. Qed.

Record Residues := SplitResidues { rleft : RS.Residues; rright : RS.Residues }.
Definition RAll := SplitResidues RS.RAll RS.RAll.
(* Project a list of integers into both components; correlations are forgotten. *)
Definition RSet (xs : list Z) := SplitResidues
  (RS.RSet (map (fun z => z mod modulus_left) xs))
  (RS.RSet (map (fun z => z mod modulus_right) xs)).
Definition rmem R z := RS.rmem modulus_left (rleft R) z /\
                       RS.rmem modulus_right (rright R) z.
Definition residues_le R S := RS.residues_le modulus_left (rleft R) (rleft S) /\
  RS.residues_le modulus_right (rright R) (rright S).
Definition rmemb R z := RS.rmemb modulus_left (rleft R) z &&
                        RS.rmemb modulus_right (rright R) z.
Definition rleb R S := RS.rleb (rleft R) (rleft S) && RS.rleb (rright R) (rright S).
(* Bottom in the componentwise product order requires both sets to be empty. *)
Definition remptyb R := RS.remptyb modulus_left (rleft R) &&
                       RS.remptyb modulus_right (rright R).
Definition residues_alpha X := SplitResidues
  (RS.residues_alpha modulus_left X) (RS.residues_alpha modulus_right X).
Definition rconst z := SplitResidues (RS.rconst modulus_left z) (RS.rconst modulus_right z).
Definition rjoin R S := SplitResidues (RS.rjoin (rleft R) (rleft S)) (RS.rjoin (rright R) (rright S)).
Definition runary op R := SplitResidues
  (RS.runary modulus_left op (rleft R)) (RS.runary modulus_right op (rright R)).
Definition radd R S := SplitResidues
  (RS.radd modulus_left (rleft R) (rleft S))
  (RS.radd modulus_right (rright R) (rright S)).
Definition rmul R S := SplitResidues
  (RS.rmul modulus_left (rleft R) (rleft S))
  (RS.rmul modulus_right (rright R) (rright S)).

Lemma rtop_sound z : rmem RAll z. Proof. split; exact I. Qed.
Lemma rset_sound xs z : In z xs -> rmem (RSet xs) z.
Proof. intro Hz. split; apply in_map_iff; exists z; auto. Qed.
Lemma rbottom_empty z : ~ rmem (RSet []) z. Proof. intros [[] _]. Qed.
Lemma rmemb_spec R z : rmemb R z=true <-> rmem R z.
Proof. unfold rmemb,rmem. rewrite Bool.andb_true_iff, !RS.rmemb_spec. reflexivity. Qed.
Lemma residues_le_refl R : residues_le R R.
Proof. split; intros z Hz; exact Hz. Qed.
Lemma residues_le_trans R S T : residues_le R S -> residues_le S T -> residues_le R T.
Proof. intros [Hp Hq] [Gp Gq]. split; intros z Hz; [apply Gp,Hp,Hz|apply Gq,Hq,Hz]. Qed.
Lemma residues_le_sound R S : residues_le R S -> forall z, rmem R z -> rmem S z.
Proof. intros [Hp Hq] z [Hzp Hzq]. split; [apply Hp,Hzp|apply Hq,Hzq]. Qed.
Lemma residues_bottom_le R : residues_le (RSet []) R.
Proof. split; intros z []. Qed.
Lemma residues_le_top R : residues_le R RAll.
Proof. split; intros z _; exact I. Qed.
Lemma rleb_sound R S : rleb R S=true -> residues_le R S.
Proof.
  unfold rleb. rewrite Bool.andb_true_iff. intros [Hp Hq].
  split; intros z Hz; eapply RS.rleb_sound; eauto.
Qed.

(* A concrete CRT witness is used only in proofs of residue equivalence and
   arithmetic exactness. *)
Definition crt a b := 28668*a - 28667*b.
Lemma crt_left a b : crt a b mod modulus_left = a mod modulus_left.
Proof.
  unfold crt,modulus_left. replace (28668*a-28667*b) with
    (a+(263*a-263*b)*109) by ring. apply Z.mod_add. discriminate.
Qed.
Lemma crt_right a b : crt a b mod modulus_right = b mod modulus_right.
Proof.
  unfold crt,modulus_right. replace (28668*a-28667*b) with
    (b+(12*a-12*b)*2389) by ring. apply Z.mod_add. discriminate.
Qed.
Lemma crt_reconstruct z : crt (z mod modulus_left) (z mod modulus_right) mod modulus = z mod modulus.
Proof.
  unfold crt,modulus_left,modulus_right,modulus.
  pose proof (Z.div_mod z 109 ltac:(discriminate)).
  pose proof (Z.div_mod z 2389 ltac:(discriminate)).
  replace (28668*(z mod 109)-28667*(z mod 2389)) with
    (z+(-12*(z/109)+263*(z/2389))*260401) by lia.
  apply Z.mod_add. discriminate.
Qed.
Lemma modulus_components x y : x mod modulus=y mod modulus <->
  x mod modulus_left=y mod modulus_left /\ x mod modulus_right=y mod modulus_right.
Proof.
  split.
  - intro H. split.
    + rewrite <- (Z.mod_mod_divide x modulus modulus_left ltac:(exists 2389;reflexivity)),
        <- (Z.mod_mod_divide y modulus modulus_left ltac:(exists 2389;reflexivity)). now rewrite H.
    + rewrite <- (Z.mod_mod_divide x modulus modulus_right ltac:(exists 109;reflexivity)),
        <- (Z.mod_mod_divide y modulus modulus_right ltac:(exists 109;reflexivity)). now rewrite H.
  - intros [Hp Hq]. rewrite <- (crt_reconstruct x), <- (crt_reconstruct y). now rewrite Hp,Hq.
Qed.
Lemma rmem_same_mod R x y : x mod modulus=y mod modulus -> rmem R x -> rmem R y.
Proof.
  intros H [Hp Hq]. apply modulus_components in H. destruct H as [Ep Eq].
  split; [eapply RS.rmem_same_mod; eauto|eapply RS.rmem_same_mod; eauto].
Qed.
Lemma rmem_crt R a b : RS.rmem modulus_left (rleft R) a ->
  RS.rmem modulus_right (rright R) b -> rmem R (crt a b).
Proof.
  intros Hp Hq. split; eapply RS.rmem_same_mod;
    [symmetry; apply crt_left|exact Hp|symmetry; apply crt_right|exact Hq].
Qed.

Lemma residues_alpha_exact X z : rmem (residues_alpha X) z <->
  (exists u, X u /\ u mod modulus_left=z mod modulus_left) /\
  (exists v, X v /\ v mod modulus_right=z mod modulus_right).
Proof.
  unfold rmem,residues_alpha; cbn [rleft rright].
  rewrite !RS.residues_alpha_exact by reflexivity. reflexivity.
Qed.
Lemma residues_covers X z : X z -> rmem (residues_alpha X) z.
Proof. intro Hz. apply residues_alpha_exact. split; exists z; auto. Qed.
Lemma residues_galois X R : residues_le (residues_alpha X) R <-> subset X (rmem R).
Proof.
  unfold residues_le,residues_alpha; cbn [rleft rright].
  rewrite !RS.residues_galois by reflexivity. unfold subset,rmem. firstorder.
Qed.
Definition residues_join (X : set Residues) := SplitResidues
  (RS.residues_alpha modulus_left (fun z => exists R, X R /\ RS.rmem modulus_left (rleft R) z))
  (RS.residues_alpha modulus_right (fun z => exists R, X R /\ RS.rmem modulus_right (rright R) z)).
Lemma residues_join_upper X R : X R -> residues_le R (residues_join X).
Proof.
  intro HR. split; intros z Hz; apply RS.residues_alpha_exact; try reflexivity;
    exists z; split; [exists R; auto|reflexivity|exists R; auto|reflexivity].
Qed.
Lemma residues_join_least X R : (forall S, X S -> residues_le S R) -> residues_le (residues_join X) R.
Proof.
  intro H. split; apply RS.residues_galois; try reflexivity;
    intros z [S [HS Hz]]; [apply (proj1 (H S HS)),Hz|apply (proj2 (H S HS)),Hz].
Qed.
Lemma remptyb_spec R : remptyb R=true <-> residues_le R (RSet []).
Proof.
  unfold remptyb,residues_le; cbn [RSet rleft rright map].
  rewrite Bool.andb_true_iff, !RS.remptyb_spec by reflexivity. reflexivity.
Qed.

Lemma rconst_sound z : rmem (rconst z) z.
Proof. split; apply RS.rconst_sound. Qed.
Lemma rconst_exact k z : rmem (rconst k) z <-> z mod modulus=k mod modulus.
Proof. unfold rmem,rconst; cbn [rleft rright]. rewrite !RS.rconst_exact,modulus_components. reflexivity. Qed.
Lemma rconst_le_set k xs : In k xs -> residues_le (rconst k) (RSet xs).
Proof.
  intro Hk. split; intros z Hz; cbn [rconst rleft rright] in Hz;
    apply RS.rconst_exact in Hz; cbn [RSet rleft rright RS.rmem];
    rewrite Hz; apply in_map_iff; exists k; auto.
Qed.
Lemma rjoin_sound R S z : rmem R z \/ rmem S z -> rmem (rjoin R S) z.
Proof. intros [[Hp Hq]|[Hp Hq]]; split; apply RS.rjoin_sound; auto. Qed.
Lemma rneg_sound R z : rmem R z -> rmem (runary Z.opp R) (-z).
Proof. intros [Hp Hq]. split; apply RS.rneg_sound; auto; reflexivity. Qed.
Lemma radd_sound R S x y : rmem R x -> rmem S y -> rmem (radd R S) (x+y).
Proof. intros [Hp Hq] [Gp Gq]. split; apply RS.radd_sound; auto; reflexivity. Qed.
Lemma rmul_sound R S x y : rmem R x -> rmem S y -> rmem (rmul R S) (x*y).
Proof. intros [Hp Hq] [Gp Gq]. split; apply RS.rmul_sound; auto; reflexivity. Qed.
Lemma rneg_preimage R z : rmem (runary Z.opp R) z -> rmem R (-z).
Proof. intros [Hp Hq]. split; apply RS.rneg_preimage; auto; reflexivity. Qed.
Lemma rneg_mono R S : residues_le R S -> residues_le (runary Z.opp R) (runary Z.opp S).
Proof. intros [Hp Hq]. split; apply RS.rneg_mono; auto; reflexivity. Qed.

(* CRT combines the independently chosen witnesses in each component. *)
Lemma radd_preimage R S z : rmem (radd R S) z ->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=(x+y) mod modulus.
Proof.
  intros [Hp Hq]. apply RS.radd_preimage in Hp,Hq; try reflexivity.
  destruct Hp as [u [v [Hu [Hv Ep]]]], Hq as [s [t [Hs [Ht Eq]]]].
  exists (crt u s),(crt v t). split; [apply rmem_crt; assumption|].
  split; [apply rmem_crt; assumption|]. apply modulus_components. split.
  - rewrite Z.add_mod, !crt_left, <- Z.add_mod by discriminate. exact Ep.
  - rewrite Z.add_mod, !crt_right, <- Z.add_mod by discriminate. exact Eq.
Qed.
Lemma rmul_preimage R S z : rmem (rmul R S) z ->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=(x*y) mod modulus.
Proof.
  intros [Hp Hq]. apply RS.rmul_preimage in Hp,Hq; try reflexivity.
  destruct Hp as [u [v [Hu [Hv Ep]]]], Hq as [s [t [Hs [Ht Eq]]]].
  exists (crt u s),(crt v t). split; [apply rmem_crt; assumption|].
  split; [apply rmem_crt; assumption|]. apply modulus_components. split.
  - rewrite Z.mul_mod, !crt_left, <- Z.mul_mod by discriminate. exact Ep.
  - rewrite Z.mul_mod, !crt_right, <- Z.mul_mod by discriminate. exact Eq.
Qed.
Lemma radd_mono R R' S S' : residues_le R R' -> residues_le S S' -> residues_le (radd R S) (radd R' S').
Proof. intros [Hp Hq] [Gp Gq]. split; apply RS.radd_mono; auto; reflexivity. Qed.
Lemma rmul_mono R R' S S' : residues_le R R' -> residues_le S S' -> residues_le (rmul R S) (rmul R' S').
Proof. intros [Hp Hq] [Gp Gq]. split; apply RS.rmul_mono; auto; reflexivity. Qed.
Theorem radd_exact R S z : rmem (radd R S) z <->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=(x+y) mod modulus.
Proof.
  split; [apply radd_preimage|]. intros [x [y [Hx [Hy He]]]].
  eapply rmem_same_mod; [symmetry;exact He|apply radd_sound;assumption].
Qed.
Theorem rmul_exact R S z : rmem (rmul R S) z <->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=(x*y) mod modulus.
Proof.
  split; [apply rmul_preimage|]. intros [x [y [Hx [Hy He]]]].
  eapply rmem_same_mod; [symmetry;exact He|apply rmul_sound;assumption].
Qed.
