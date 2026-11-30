From Stdlib Require Import List ZArith Lia Ring Bool Znumtheory ClassicalEpsilon.
From DAnalyzer.Foundations Require Export Sets.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Finite residue sets for an arbitrary positive modulus. The executable
   representation keeps a compact top constructor and sparse lists. *)
Module ResidueSet.
Inductive Residues := RAll | RSet (elements : list Z).

Section Modulus.
Context (modulus : Z) (modulus_positive : 0 < modulus).

Definition rmem R z := match R with RAll => True | RSet xs => In (z mod modulus) xs end.

Definition canonical_residueb r := Z.leb 0 r && Z.ltb r modulus.

Definition residue_elements R := match R with
  | RAll => map Z.of_nat (seq 0 (Z.to_nat modulus))
  | RSet xs => filter canonical_residueb xs
  end.

Definition rmemb R z := match R with RAll => true | RSet xs => existsb (Z.eqb (z mod modulus)) xs end.

Definition rleb R S := match R,S with
  | _,RAll => true | RAll,_ => false
  | RSet xs,RSet ys => forallb (fun x => existsb (Z.eqb x) ys) xs end.

Definition remptyb R := match R with RAll => false | RSet xs =>
  match residue_elements (RSet xs) with [] => true | _ => false end end.

Definition residues_le R S := forall z, rmem R z -> rmem S z.

Definition residues_alpha (X : set Z) : Residues := RSet
  (filter (fun r => if excluded_middle_informative (exists z, X z /\ z mod modulus=r)
                   then true else false) (residue_elements RAll)).

Definition rconst z := RSet [z mod modulus].

Definition rjoin R S := match R,S with RSet xs,RSet ys => RSet (xs++ys) | _,_ => RAll end.

Definition runary (op : Z -> Z) R := match R with
  | RAll => RAll
  | RSet xs => RSet (map (fun x => op x mod modulus) (residue_elements (RSet xs)))
  end.

Definition rbinary (op : Z -> Z -> Z) R S :=
  RSet (flat_map (fun x => map (fun y => op x y mod modulus) (residue_elements S))
                 (residue_elements R)).

Definition radd R S := match R,S with
  | RAll,RAll => RAll
  | RAll,RSet ys => match residue_elements (RSet ys) with [] => RSet [] | _ => RAll end
  | RSet xs,RAll => match residue_elements (RSet xs) with [] => RSet [] | _ => RAll end
  | RSet _,RSet _ => rbinary Z.add R S
  end.

Definition rscale_all xs :=
  match residue_elements (RSet xs) with
  | [] => RSet []
  | [k] => if Z.eqb k 0 then RSet [0] else
           if Z.eqb (Z.gcd k modulus) 1 then RAll else rbinary Z.mul (RSet [k]) RAll
  | ks => rbinary Z.mul (RSet ks) RAll
  end.

Definition rmul R S := match R,S with
  | RAll,RAll => RAll
  | RAll,RSet ys => rscale_all ys
  | RSet xs,RAll => rscale_all xs
  | RSet _,RSet _ => rbinary Z.mul R S
  end.

Lemma residue_elements_spec R r :
  In r (residue_elements R) <-> 0 <= r < modulus /\ rmem R r.
Proof.
  destruct R as [|xs]; cbn [residue_elements rmem].
  - rewrite in_map_iff. split.
    + intros [n [<- Hn]]. apply in_seq in Hn.
      pose proof (Z2Nat.id modulus ltac:(pose proof modulus_positive; lia)).
      split; [lia|tauto].
    + intros [Hr _]. exists (Z.to_nat r). split; [apply Z2Nat.id; lia|].
      apply in_seq. pose proof (Z2Nat.id r ltac:(lia)).
      pose proof (Z2Nat.id modulus ltac:(pose proof modulus_positive; lia)). lia.
  - rewrite filter_In. unfold canonical_residueb.
    rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. split.
    + intros [Hin Hr]. split; [exact Hr|]. now rewrite Z.mod_small by lia.
    + intros [Hr Hin]. rewrite Z.mod_small in Hin by lia. tauto.
Qed.

Lemma residue_elements_member R z : rmem R z -> In (z mod modulus) (residue_elements R).
Proof.
  intro Hz. apply residue_elements_spec. split; [apply Z.mod_pos_bound, modulus_positive|].
  destruct R; cbn in *; [tauto|]. now rewrite Z.mod_mod by (pose proof modulus_positive; lia).
Qed.

Lemma rmem_mod R z : rmem R (z mod modulus) <-> rmem R z.
Proof. destruct R; cbn; [tauto|]. rewrite Z.mod_mod by (pose proof modulus_positive;lia). tauto. Qed.

Lemma residues_alpha_exact X z : rmem (residues_alpha X) z <->
  exists v, X v /\ v mod modulus=z mod modulus.
Proof.
  unfold residues_alpha,rmem. rewrite filter_In. split.
  - intros [Hrange H]. destruct (excluded_middle_informative _) as [Hex|Hno];[exact Hex|discriminate].
  - intro H. split.
    + apply residue_elements_spec. split;[apply Z.mod_pos_bound,modulus_positive|exact I].
    + destruct (excluded_middle_informative _) as [Hex|Hno];[reflexivity|contradiction].
Qed.

Lemma residues_galois X R : residues_le (residues_alpha X) R <-> subset X (rmem R).
Proof.
  split.
  - intros H z Hz. apply H,residues_alpha_exact. exists z;auto.
  - intros H z Hz. apply residues_alpha_exact in Hz. destruct Hz as [v [Hv He]].
    specialize (H v Hv). destruct R;[exact I|]. cbn in *. rewrite <-He. exact H.
Qed.

Lemma rconst_sound z : rmem (rconst z) z. Proof. left; reflexivity. Qed.

Lemma rjoin_sound R S z : rmem R z \/ rmem S z -> rmem (rjoin R S) z.
Proof. destruct R,S; cbn; try tauto. rewrite in_app_iff. tauto. Qed.

Lemma runary_member op R x : rmem R x ->
  rmem (runary op R) (op (x mod modulus)).
Proof.
  destruct R; cbn [runary rmem]; [tauto|]. intro Hx.
  apply in_map_iff. exists (x mod modulus). split; [reflexivity|].
  apply residue_elements_member, Hx.
Qed.

Lemma rbinary_member op R S x y : rmem R x -> rmem S y ->
  rmem (rbinary op R S) (op (x mod modulus) (y mod modulus)).
Proof.
  intros Hx Hy. unfold rbinary. cbn [rmem]. apply in_flat_map.
  exists (x mod modulus). split; [apply residue_elements_member,Hx|].
  apply in_map_iff. exists (y mod modulus). split; [reflexivity|apply residue_elements_member,Hy].
Qed.

Lemma rbinary_spec op R S z : rmem (rbinary op R S) z <->
  exists x y, In x (residue_elements R) /\ In y (residue_elements S) /\
              z mod modulus = op x y mod modulus.
Proof.
  unfold rbinary. cbn [rmem]. rewrite in_flat_map. split.
  - intros [x [Hx Hy]]. apply in_map_iff in Hy. destruct Hy as [y [He Hy]].
    exists x,y. auto.
  - intros [x [y [Hx [Hy He]]]]. exists x. split; [exact Hx|].
    apply in_map_iff. exists y. auto.
Qed.

Lemma rneg_sound R z : rmem R z -> rmem (runary Z.opp R) (-z).
Proof.
  intro Hz. pose proof (runary_member Z.opp R z Hz) as H.
  destruct (runary Z.opp R); cbn in *; [tauto|].
  change (In ((0-z) mod modulus) elements).
  change (In ((0-z mod modulus) mod modulus) elements) in H.
  now rewrite Zminus_mod_idemp_r in H.
Qed.

Lemma rbinary_add_sound R S x y : rmem R x -> rmem S y -> rmem (rbinary Z.add R S) (x+y).
Proof.
  intros Hx Hy. pose proof (rbinary_member Z.add R S x y Hx Hy) as H.
  unfold rbinary in *. cbn [rmem] in *.
  now rewrite <- Z.add_mod in H by (pose proof modulus_positive; lia).
Qed.

Lemma rbinary_mul_sound R S x y : rmem R x -> rmem S y -> rmem (rbinary Z.mul R S) (x*y).
Proof.
  intros Hx Hy. pose proof (rbinary_member Z.mul R S x y Hx Hy) as H.
  unfold rbinary in *. cbn [rmem] in *.
  now rewrite <- Z.mul_mod in H by (pose proof modulus_positive; lia).
Qed.

Lemma radd_sound R S x y : rmem R x -> rmem S y -> rmem (radd R S) (x+y).
Proof.
  destruct R as [|xs],S as [|ys]; intros Hx Hy; cbn [radd]; try tauto.
  - pose proof (residue_elements_member (RSet ys) y Hy) as H.
    destruct (residue_elements (RSet ys)); [contradiction|exact I].
  - pose proof (residue_elements_member (RSet xs) x Hx) as H.
    destruct (residue_elements (RSet xs)); [contradiction|exact I].
  - apply rbinary_add_sound; assumption.
Qed.

Lemma rscale_all_sound xs x y : rmem (RSet xs) x -> rmem (rscale_all xs) (x*y).
Proof.
  intro Hx. pose proof (residue_elements_member (RSet xs) x Hx) as Hin.
  unfold rscale_all. destruct (residue_elements (RSet xs)) as [|k ks] eqn:He; [contradiction|].
  destruct ks as [|k' ks].
  - destruct (Z.eqb_spec k 0) as [->|Hk].
    + cbn in Hin. destruct Hin as [Heq|[]]. cbn [rmem]. left.
      rewrite Z.mul_mod by (pose proof modulus_positive; lia). rewrite <- Heq. cbn.
      reflexivity.
    + destruct (Z.eqb (Z.gcd k modulus) 1); [exact I|].
      apply rbinary_mul_sound; [cbn;exact Hin|exact I].
  - apply rbinary_mul_sound; [|exact I]. cbn [rmem]. exact Hin.
Qed.

Lemma rmul_sound R S x y : rmem R x -> rmem S y -> rmem (rmul R S) (x*y).
Proof.
  destruct R as [|xs],S as [|ys]; intros Hx Hy; cbn [rmul]; try tauto.
  - rewrite Z.mul_comm. apply rscale_all_sound,Hy.
  - apply rscale_all_sound,Hx.
  - apply rbinary_mul_sound; assumption.
Qed.

Lemma rmemb_spec R z : rmemb R z=true <-> rmem R z.
Proof.
  destruct R; cbn; [intuition|]. rewrite existsb_exists. split.
  - intros [v [Hv He]]. apply Z.eqb_eq in He. now subst.
  - intros H. exists (z mod modulus). split; [exact H|apply Z.eqb_refl].
Qed.

Lemma rleb_sound R S : rleb R S=true -> forall z, rmem R z -> rmem S z.
Proof.
  destruct R,S; cbn; try discriminate; try tauto.
  intros H z Hz. rewrite forallb_forall in H. specialize (H _ Hz).
  apply existsb_exists in H. destruct H as [v [Hv He]]. apply Z.eqb_eq in He. now subst.
Qed.

Lemma rmem_same_mod R x y : x mod modulus=y mod modulus -> rmem R x -> rmem R y.
Proof. destruct R; cbn; congruence. Qed.

Lemma residue_elements_rmem R z : rmem (RSet (residue_elements R)) z <-> rmem R z.
Proof.
  change (In (z mod modulus) (residue_elements R) <-> rmem R z).
  rewrite residue_elements_spec,rmem_mod.
  pose proof (Z.mod_pos_bound z modulus modulus_positive). tauto.
Qed.

Lemma residue_elements_mono R S : residues_le R S -> incl (residue_elements R) (residue_elements S).
Proof.
  intros H z Hz. apply residue_elements_spec in Hz. apply residue_elements_spec.
  destruct Hz as [Hb Hm]. split;[exact Hb|apply H,Hm].
Qed.

Lemma rbinary_preimage op R S z : rmem (rbinary op R S) z ->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=op x y mod modulus.
Proof.
  rewrite rbinary_spec. intros [x [y [Hx [Hy He]]]].
  apply residue_elements_spec in Hx,Hy. exists x,y. tauto.
Qed.

Lemma rbinary_mono op R R' S S' :
  residues_le R R' -> residues_le S S' -> residues_le (rbinary op R S) (rbinary op R' S').
Proof.
  intros HR HS z Hz. apply rbinary_spec in Hz. apply rbinary_spec.
  destruct Hz as [x [y [Hx [Hy He]]]]. exists x,y. split.
  - apply (residue_elements_mono HR),Hx.
  - split; [apply (residue_elements_mono HS),Hy|exact He].
Qed.

Lemma rneg_preimage R z : rmem (runary Z.opp R) z -> rmem R (-z).
Proof.
  destruct R as [|xs]; [tauto|]. cbn [runary rmem]. intro H.
  apply in_map_iff in H. destruct H as [x [He Hx]].
  apply residue_elements_spec in Hx. destruct Hx as [Hbound Hmem].
  change (In ((0-z) mod modulus) xs).
  rewrite <- Zminus_mod_idemp_r, <- He.
  change (In ((0-(0-x) mod modulus) mod modulus) xs).
  rewrite Zminus_mod_idemp_r.
  replace (0-(0-x)) with x by ring. exact Hmem.
Qed.

Lemma rneg_mono R S : residues_le R S -> residues_le (runary Z.opp R) (runary Z.opp S).
Proof.
  intros H z Hz. replace z with (-(-z)) by ring.
  apply rneg_sound,H,rneg_preimage,Hz.
Qed.

Lemma residue_elements_sound R z : In z (residue_elements R) -> rmem R z.
Proof. intro H. apply residue_elements_spec in H. exact (proj2 H). Qed.

Lemma radd_preimage R S z : rmem (radd R S) z ->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=(x+y) mod modulus.
Proof.
  destruct R as [|xs],S as [|ys]; cbn [radd].
  - intros _. exists z,0. repeat split; try exact I. now rewrite Z.add_0_r.
  - destruct (residue_elements (RSet ys)) as [|k ks] eqn:Hks; [contradiction|].
    intros _. assert (Hk : rmem (RSet ys) k).
    { apply residue_elements_sound. rewrite Hks. left;reflexivity. }
    exists (z-k),k. repeat split; try assumption; try exact I. f_equal. ring.
  - destruct (residue_elements (RSet xs)) as [|k ks] eqn:Hks; [contradiction|].
    intros _. assert (Hk : rmem (RSet xs) k).
    { apply residue_elements_sound. rewrite Hks. left;reflexivity. }
    exists k,(z-k). repeat split; try assumption; try exact I. f_equal. ring.
  - apply rbinary_preimage.
Qed.

Lemma radd_mono R R' S S' :
  residues_le R R' -> residues_le S S' -> residues_le (radd R S) (radd R' S').
Proof.
  intros HR HS z Hz. apply radd_preimage in Hz. destruct Hz as [x [y [Hx [Hy He]]]].
  eapply rmem_same_mod; [symmetry;exact He|]. apply radd_sound; [apply HR,Hx|apply HS,Hy].
Qed.

Lemma rscale_all_preimage xs z : rmem (rscale_all xs) z ->
  exists x y, rmem (RSet xs) x /\ z mod modulus=(x*y) mod modulus.
Proof.
  unfold rscale_all. destruct (residue_elements (RSet xs)) as [|k ks] eqn:Hks; [contradiction|].
  assert (Hk : rmem (RSet xs) k).
  { apply residue_elements_sound. rewrite Hks. left;reflexivity. }
  destruct ks as [|k' ks].
  - destruct (Z.eqb_spec k 0) as [->|Hk0].
    + cbn [rmem]. intros [He|[]]. exists 0,0. split; [exact Hk|]. symmetry;exact He.
    + destruct (Z.eqb_spec (Z.gcd k modulus) 1) as [Hunit|Hnonunit].
      * intros _. destruct (Z.gcd_bezout k modulus 1 Hunit) as [u [v Huv]].
        exists k,(u*z). split; [exact Hk|].
        replace (k*(u*z)) with ((u*k)*z) by ring.
        replace (u*k) with (1-v*modulus) by lia.
        replace ((1-v*modulus)*z) with (z+(-v*z)*modulus) by ring.
        rewrite Z.mod_add by (pose proof modulus_positive;lia). reflexivity.
      * intro H. apply rbinary_preimage in H. destruct H as [x [y [Hx [_ He]]]].
        exists x,y. split; [|exact He]. rewrite <- Hks in Hx. apply residue_elements_rmem,Hx.
  - intro H. apply rbinary_preimage in H. destruct H as [x [y [Hx [_ He]]]].
    exists x,y. split; [|exact He]. rewrite <- Hks in Hx. apply residue_elements_rmem,Hx.
Qed.

Lemma rmul_preimage R S z : rmem (rmul R S) z ->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=(x*y) mod modulus.
Proof.
  destruct R as [|xs],S as [|ys]; cbn [rmul].
  - intros _. exists z,1. repeat split; try exact I. now rewrite Z.mul_1_r.
  - intro H. apply rscale_all_preimage in H. destruct H as [x [y [Hx He]]].
    exists y,x. repeat split; try assumption; try exact I. now rewrite Z.mul_comm.
  - intro H. apply rscale_all_preimage in H. destruct H as [x [y [Hx He]]].
    exists x,y. repeat split; assumption || exact I.
  - apply rbinary_preimage.
Qed.

Lemma rmul_mono R R' S S' :
  residues_le R R' -> residues_le S S' -> residues_le (rmul R S) (rmul R' S').
Proof.
  intros HR HS z Hz. apply rmul_preimage in Hz. destruct Hz as [x [y [Hx [Hy He]]]].
  eapply rmem_same_mod; [symmetry;exact He|]. apply rmul_sound; [apply HR,Hx|apply HS,Hy].
Qed.

Lemma remptyb_spec R : remptyb R=true <-> residues_le R (RSet []).
Proof.
  destruct R as [|xs]; cbn [remptyb].
  - split; [discriminate|]. intro H. exfalso. exact (H 0 I).
  - destruct (residue_elements (RSet xs)) as [|k ks] eqn:He.
    + split; [|reflexivity]. intros _ z Hz.
      pose proof (residue_elements_member (RSet xs) z Hz) as H. rewrite He in H. contradiction.
    + split; [discriminate|]. intro H. exfalso. apply (H k),residue_elements_sound.
      rewrite He. left;reflexivity.
Qed.

Theorem radd_exact R S z : rmem (radd R S) z <->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=(x+y) mod modulus.
Proof.
  split;[apply radd_preimage|]. intros [x [y [Hx [Hy He]]]].
  eapply rmem_same_mod;[symmetry;exact He|apply radd_sound;assumption].
Qed.

Theorem rmul_exact R S z : rmem (rmul R S) z <->
  exists x y, rmem R x /\ rmem S y /\ z mod modulus=(x*y) mod modulus.
Proof.
  split;[apply rmul_preimage|]. intros [x [y [Hx [Hy He]]]].
  eapply rmem_same_mod;[symmetry;exact He|apply rmul_sound;assumption].
Qed.

Lemma rconst_exact k z : rmem (rconst k) z <-> z mod modulus=k mod modulus.
Proof. cbn [rmem rconst]. split;[intros [H|[]];symmetry;exact H|intro H;left;symmetry;exact H]. Qed.

End Modulus.
End ResidueSet.
