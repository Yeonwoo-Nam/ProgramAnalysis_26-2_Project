From Stdlib Require Import Lia Ring Bool.
From DAnalyzer.Watermark Require Export AbstractMemory.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Section 2: executable residue, interval, and congruence arithmetic. *)

(* Definitions. *)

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

Definition iconst z := IRange (Some z) (Some z).

Definition badd (a b : option Z) :=
  match a,b with Some x,Some y => Some (x+y) | _,_ => None end.

Definition ineg_raw i := match i with IEmpty => IEmpty |
  IRange l u => IRange (option_map Z.opp u) (option_map Z.opp l) end.

Definition iadd_raw i j := match i,j with
  | IRange l u,IRange l' u' => IRange (badd l l') (badd u u')
  | _,_ => IEmpty end.

Definition imin (a b : option Z) :=
  match a,b with Some x,Some y => Some (Z.min x y) | _,_ => None end.

Definition imax (a b : option Z) :=
  match a,b with Some x,Some y => Some (Z.max x y) | _,_ => None end.

Definition ijoin_raw i j := match i,j with
  | IEmpty,_ => j | _,IEmpty => i
  | IRange l u,IRange l' u' => IRange (imin l l') (imax u u') end.

Definition bmul (a b : option Z) : option Z :=
  match a,b with
  | Some x,Some y => Some (x*y)
  | Some x,None => if Z.eqb x 0 then Some 0 else None
  | None,Some y => if Z.eqb y 0 then Some 0 else None
  | None,None => None
  end.

Definition nonnegative i := match i with
  | IRange (Some l) _ => Z.leb 0 l | _ => false end.

Definition nonpositive i := match i with
  | IRange _ (Some u) => Z.leb u 0 | _ => false end.

Definition imul_raw i j :=
  match i,j with
  | IEmpty,_ | _,IEmpty => IEmpty
  | IRange l u,IRange p q =>
    if nonnegative i then
      if nonnegative j then IRange (bmul l p) (bmul u q)
      else if nonpositive j then IRange (bmul u p) (bmul l q)
      else IRange (bmul u p) (bmul u q)
    else if nonpositive i then
      if nonnegative j then IRange (bmul l q) (bmul u p)
      else if nonpositive j then IRange (bmul u q) (bmul l p)
      else IRange (bmul l q) (bmul l p)
    else
      if nonnegative j then IRange (bmul l q) (bmul u q)
      else if nonpositive j then IRange (bmul u p) (bmul l p)
      else IRange (imin (bmul l q) (bmul u p))
                  (imax (bmul l p) (bmul u q))
  end.

Definition ineg i := ineg_raw (inormalize i).

Definition iadd i j := iadd_raw (inormalize i) (inormalize j).

Definition ijoin i j := ijoin_raw (inormalize i) (inormalize j).

Definition imul i j := imul_raw (inormalize i) (inormalize j).

Definition iscale k i := imul (iconst k) i.

Definition isingle i : option Z := match i with
  | IRange (Some l) (Some u) => if Z.eqb l u then Some l else None
  | _ => None end.

Definition cconst z := Cong 0 z.

Definition cneg c := match c with CEmpty => CEmpty | Cong d r => cnorm d (-r) end.

Definition cadd c c' := match c,c' with Cong d r,Cong e s => cnorm (Z.gcd d e) (r+s) | _,_ => CEmpty end.

Definition cscale k c := match c with CEmpty => CEmpty | Cong d r => cnorm (k*d) (k*r) end.

Definition cmul c c' := match c,c' with
  | Cong d r,Cong e s => cnorm (Z.gcd (d*e) (Z.gcd (d*s) (e*r))) (r*s)
  | _,_ => CEmpty end.

Definition cjoin c c' := match c,c' with
  | CEmpty,_ => cnormalize c' | _,CEmpty => cnormalize c
  | Cong d r,Cong e s => cnorm (Z.gcd d (Z.gcd e (r-s))) r end.

Definition align_lower d r l := l + (r-l) mod d.

Definition align_upper d r u := u - (u-r) mod d.

Definition sconst z := {|fi:=iconst z;fc:=cconst z|}.

Definition sjoin a b := {|fi:=ijoin (fi a) (fi b);fc:=cjoin (fc a) (fc b)|}.

Definition sadd a b := {|fi:=iadd (fi a) (fi b);fc:=cadd (fc a) (fc b)|}.

Definition smul a b := {|fi:=imul (fi a) (fi b);fc:=cmul (fc a) (fc b)|}.

Definition sneg a := {|fi:=ineg (fi a);fc:=cneg (fc a)|}.

Definition sscale k a := {|fi:=iscale k (fi a);fc:=cscale k (fc a)|}.

Definition vconst z := {|vr:=rconst z;vs:=sconst z|}.

Definition vadd a b := {|vr:=radd (vr a) (vr b);vs:=sadd (vs a) (vs b)|}.

Definition vmul a b := {|vr:=rmul (vr a) (vr b);vs:=smul (vs a) (vs b)|}.

Definition vneg a := {|vr:=runary Z.opp (vr a);vs:=sneg (vs a)|}.

Definition vscale k a := {|vr:=rmul (rconst k) (vr a);vs:=sscale k (vs a)|}.

Definition bool_value : FValue := {|vr:=RSet [0;1];vs:={|fi:=IRange (Some 0) (Some 1);fc:=ctop|}|}.

Definition lower_max (a b : option Z) := match a,b with
  | None,x | x,None => x | Some x,Some y => Some (Z.max x y) end.

Definition upper_min (a b : option Z) := match a,b with
  | None,x | x,None => x | Some x,Some y => Some (Z.min x y) end.

Definition imeet i j := match i,j with
  | IRange l u,IRange p q => inormalize (IRange (lower_max l p) (upper_min u q))
  | _,_ => IEmpty end.

(* Properties. *)

Lemma inormalize_spec i z : imem (inormalize i) z <-> imem i z.
Proof.
  destruct i as [|[l|] [u|]]; cbn [inormalize]; try reflexivity.
  destruct (Z.leb_spec l u); cbn; intuition lia.
Qed.

Lemma imeet_spec i j z : imem (imeet i j) z <-> imem i z /\ imem j z.
Proof.
  destruct i as [|[l|] [u|]],j as [|[p|] [q|]]; cbn [imeet];
    rewrite ?inormalize_spec; cbn [imem lower_max upper_min];
    repeat match goal with
    | |- context[Z.min ?x ?y] => destruct (Z.min_spec x y) as [[? ->]|[? ->]]
    | |- context[Z.max ?x ?y] => destruct (Z.max_spec x y) as [[? ->]|[? ->]]
    end; intuition lia.
Qed.

Lemma imeet_mono i j p q : interval_le i j -> interval_le p q ->
  interval_le (imeet i p) (imeet j q).
Proof.
  intros Hij Hpq z Hz. apply imeet_spec in Hz. apply imeet_spec.
  split;[apply Hij|apply Hpq];tauto.
Qed.

Lemma iconst_sound z : imem (iconst z) z. Proof. split; lia. Qed.

Lemma iconst_exact k z : imem (iconst k) z -> z=k. Proof. cbn; lia. Qed.

Lemma itop_sound z : imem itop z. Proof. split; exact I. Qed.

Lemma ineg_raw_sound i z : imem i z -> imem (ineg_raw i) (-z).
Proof. destruct i as [|[l|] [u|]]; cbn; intuition lia. Qed.

Lemma iadd_raw_sound i j x y : imem i x -> imem j y -> imem (iadd_raw i j) (x+y).
Proof. destruct i as [|[l|] [u|]],j as [|[l'|] [u'|]]; cbn; intuition lia. Qed.

Lemma ijoin_raw_sound i j z : imem i z \/ imem j z -> imem (ijoin_raw i j) z.
Proof.
  destruct i as [|[l|] [u|]],j as [|[l'|] [u'|]]; cbn;
    repeat match goal with
    | |- context[Z.min ?x ?y] => destruct (Z.min_spec x y) as [[? ->]|[? ->]]
    | |- context[Z.max ?x ?y] => destruct (Z.max_spec x y) as [[? ->]|[? ->]]
    end; intuition lia.
Qed.

Lemma isingle_sound i k z : isingle i=Some k -> imem i z -> z=k.
Proof.
  destruct i as [|[l|] [u|]]; cbn; try discriminate.
  destruct (Z.eqb l u) eqn:H; [apply Z.eqb_eq in H; subst|discriminate].
  intros E Hz. inversion E; subst. cbn in Hz. lia.
Qed.

Lemma imul_raw_sound i j x y : imem i x -> imem j y -> imem (imul_raw i j) (x*y).
Proof.
  destruct i as [|[l|] [u|]],j as [|[p|] [q|]]; cbn [imem]; try tauto;
    intros Hx Hy; unfold imul_raw, nonnegative, nonpositive, bmul, imin, imax.
  all: repeat match goal with
    | |- context[Z.leb ?a ?b] => destruct (Z.leb_spec a b)
    | |- context[Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); subst
    end; cbn in *; try lia.
  all: repeat match goal with
    | |- context[Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->]|[? ->]]
    | |- context[Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->]|[? ->]]
    end; cbn in *; try (intuition nia).
  all: destruct (Z_le_gt_dec 0 x); destruct (Z_le_gt_dec 0 y); intuition nia.
Qed.

Lemma ineg_sound i z : imem i z -> imem (ineg i) (-z).
Proof. intro H. apply ineg_raw_sound, inormalize_spec, H. Qed.

Lemma iadd_sound i j x y : imem i x -> imem j y -> imem (iadd i j) (x+y).
Proof. intros Hx Hy. apply iadd_raw_sound; apply inormalize_spec; assumption. Qed.

Lemma ijoin_sound i j z : imem i z \/ imem j z -> imem (ijoin i j) z.
Proof. intros [H|H]; apply ijoin_raw_sound; [left|right]; apply inormalize_spec,H. Qed.

Lemma imul_sound i j x y : imem i x -> imem j y -> imem (imul i j) (x*y).
Proof. intros Hx Hy. apply imul_raw_sound; apply inormalize_spec; assumption. Qed.

Lemma iscale_sound k i z : imem i z -> imem (iscale k i) (k*z).
Proof. intro Hz. apply imul_sound; [apply iconst_sound|exact Hz]. Qed.

Lemma imemb_spec i z : imemb i z=true <-> imem i z.
Proof.
  destruct i as [|[l|] [u|]]; cbn; rewrite ?Bool.andb_true_iff, ?Z.leb_le; intuition congruence.
Qed.

Lemma ileb_sound i j : ileb i j=true -> forall z, imem i z -> imem j z.
Proof.
  destruct i as [|[l|] [u|]],j as [|[l'|] [u'|]]; cbn;
    rewrite ?Bool.andb_true_iff, ?Z.leb_le; intuition lia.
Qed.

Lemma cnormalize_spec c z : cmem (cnormalize c) z <-> cmem c z.
Proof. destruct c; [reflexivity|apply cnorm_spec]. Qed.

Lemma ctop_sound z : cmem ctop z. Proof. exists z. ring. Qed.

Lemma cconst_sound z : cmem (cconst z) z. Proof. exists 0. ring. Qed.

Lemma cconst_exact k z : cmem (cconst k) z -> z=k. Proof. intros [q H]; cbn in H; lia. Qed.

Lemma cneg_sound c z : cmem c z -> cmem (cneg c) (-z).
Proof. destruct c; [contradiction|]. intros [q ->]. apply cnorm_spec. exists (-q). ring. Qed.

Lemma cscale_sound k c z : cmem c z -> cmem (cscale k c) (k*z).
Proof. destruct c; [contradiction|]. intros [q ->]. apply cnorm_spec. exists q. ring. Qed.

Lemma cadd_sound c c' x y : cmem c x -> cmem c' y -> cmem (cadd c c') (x+y).
Proof.
  destruct c,c'; try contradiction. intros [q ->] [q' ->]. apply cnorm_spec, cmem_divide.
  destruct (Z.gcd_divide_l step step0) as [a Ha], (Z.gcd_divide_r step step0) as [b Hb].
  exists (q*a+q'*b). nia.
Qed.

Lemma cmul_sound c c' x y : cmem c x -> cmem c' y -> cmem (cmul c c') (x*y).
Proof.
  destruct c as [|d r],c' as [|e s]; try contradiction.
  intros [q ->] [q' ->]. apply cnorm_spec, cmem_divide.
  destruct (Z.gcd_divide_l (d*e) (Z.gcd (d*s) (e*r))) as [a Ha].
  pose proof (Z.gcd_divide_r (d*e) (Z.gcd (d*s) (e*r))) as Hb.
  pose proof (Z.divide_trans _ _ _ Hb (Z.gcd_divide_l (d*s) (e*r))) as Hc.
  pose proof (Z.divide_trans _ _ _ Hb (Z.gcd_divide_r (d*s) (e*r))) as Hd.
  destruct Hc as [b Hc], Hd as [c Hd].
  remember (Z.gcd (d*e) (Z.gcd (d*s) (e*r))) as g in *.
  exists (q*q'*a+q*b+q'*c).
  replace ((d*q+r)*(e*q'+s)-r*s) with ((d*e)*(q*q')+(d*s)*q+(e*r)*q') by ring.
  rewrite Ha,Hc,Hd. ring.
Qed.

Lemma cjoin_sound c c' z : cmem c z \/ cmem c' z -> cmem (cjoin c c') z.
Proof.
  destruct c as [|d r],c' as [|e s]; cbn [cjoin cnormalize];
    rewrite ?cnorm_spec; try (cbn [cmem]; tauto).
  intros [[q Hq]|[q Hq]]; apply cmem_divide.
  - destruct (Z.gcd_divide_l d (Z.gcd e (r-s))) as [a Ha]. exists (q*a). nia.
  - pose proof (Z.gcd_divide_r d (Z.gcd e (r-s))) as Hg.
    destruct (Z.divide_trans _ _ _ Hg (Z.gcd_divide_l e (r-s))) as [a Ha].
    destruct (Z.divide_trans _ _ _ Hg (Z.gcd_divide_r e (r-s))) as [b Hb].
    exists (q*a-b). nia.
Qed.

Lemma dividesb_spec d z : dividesb d z=true <-> (d | z).
Proof.
  unfold dividesb. destruct (Z.eqb d 0) eqn:H.
  - apply Z.eqb_eq in H; subst. rewrite Z.eqb_eq. split.
    + intros ->. exists 0. reflexivity.
    + intros [q Hq]. lia.
  - apply Z.eqb_neq in H. rewrite Z.eqb_eq. apply Z.mod_divide, H.
Qed.

Lemma cmemb_spec c z : cmemb c z=true <-> cmem c z.
Proof. destruct c; cbn; [intuition discriminate|rewrite dividesb_spec; symmetry; apply cmem_divide]. Qed.

Lemma cleb_sound c c' : cleb c c'=true -> forall z, cmem c z -> cmem c' z.
Proof.
  destruct c as [|d r],c' as [|e s]; cbn; try discriminate; try tauto.
  rewrite Bool.andb_true_iff, !dividesb_spec.
  intros [[a Ha] [b Hb]] z [q Hq]. exists (q*a+b). nia.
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

Lemma stop_sound z : smem stop z. Proof. split; [apply itop_sound|apply ctop_sound]. Qed.

Lemma sconst_sound z : smem (sconst z) z. Proof. split; [apply iconst_sound|apply cconst_sound]. Qed.

Lemma sadd_sound a b x y : smem a x -> smem b y -> smem (sadd a b) (x+y).
Proof. intros [] []; split; [apply iadd_sound|apply cadd_sound]; assumption. Qed.

Lemma smul_sound a b x y : smem a x -> smem b y -> smem (smul a b) (x*y).
Proof. intros [] []; split; [apply imul_sound|apply cmul_sound]; assumption. Qed.

Lemma sneg_sound a x : smem a x -> smem (sneg a) (-x).
Proof. intros []; split; [apply ineg_sound|apply cneg_sound]; assumption. Qed.

Lemma sscale_sound k a x : smem a x -> smem (sscale k a) (k*x).
Proof. intros []; split; [apply iscale_sound|apply cscale_sound]; assumption. Qed.

Lemma sjoin_sound a b z : smem a z \/ smem b z -> smem (sjoin a b) z.
Proof. intros [[]|[]]; split; [apply ijoin_sound|apply cjoin_sound|apply ijoin_sound|apply cjoin_sound]; auto. Qed.

Lemma smemb_spec a z : smemb a z=true <-> smem a z.
Proof. unfold smemb,smem. rewrite Bool.andb_true_iff, imemb_spec, cmemb_spec. tauto. Qed.

Lemma sleb_sound a b : sleb a b=true -> forall z, smem a z -> smem b z.
Proof. unfold sleb,smem. rewrite Bool.andb_true_iff. intros [Hi Hc] z []. split; [eapply ileb_sound|eapply cleb_sound]; eauto. Qed.

Lemma vtop_sound z : vmem vtop z. Proof. split; [exact I|apply stop_sound]. Qed.

Lemma vconst_sound z : vmem (vconst z) z. Proof. split; [apply rconst_sound|apply sconst_sound]. Qed.

Lemma vadd_sound a b x y : vmem a x -> vmem b y -> vmem (vadd a b) (x+y).
Proof. intros [] []; split; [apply radd_sound|apply sadd_sound]; assumption. Qed.

Lemma vmul_sound a b x y : vmem a x -> vmem b y -> vmem (vmul a b) (x*y).
Proof. intros [] []; split; [apply rmul_sound|apply smul_sound]; assumption. Qed.

Lemma vneg_sound a x : vmem a x -> vmem (vneg a) (-x).
Proof. intros []; split; [apply rneg_sound|apply sneg_sound]; assumption. Qed.

Lemma vscale_sound k a x : vmem a x -> vmem (vscale k a) (k*x).
Proof. intros []; split; [apply rmul_sound; [apply rconst_sound|assumption]|apply sscale_sound; assumption]. Qed.

Lemma vmemb_spec a z : vmemb a z=true <-> vmem a z.
Proof. unfold vmemb,vmem. rewrite Bool.andb_true_iff, rmemb_spec,smemb_spec. tauto. Qed.

Lemma interval_le_refl i : interval_le i i. Proof. intros z Hz;exact Hz. Qed.

Lemma interval_le_trans i j k : interval_le i j -> interval_le j k -> interval_le i k.
Proof. intros H1 H2 z Hz. apply H2,H1,Hz. Qed.

Lemma ileb_complete_nonempty i j :
  (exists x, imem i x) -> interval_le i j -> ileb i j=true.
Proof.
  intros [x Hx] H. unfold interval_le in H.
  destruct i as [|[l|] [u|]],j as [|[p|] [q|]];
    cbn [imem] in Hx,H; try contradiction;
    cbn [ileb lower_le upper_le]; try reflexivity;
    repeat rewrite Bool.andb_true_iff;
    repeat rewrite Z.leb_le.
  all: try pose proof (H x Hx) as Hvalue.
  all: try pose proof (H l ltac:(lia)) as Hlower.
  all: try pose proof (H u ltac:(lia)) as Hupper.
  all: try pose proof (H (Z.min x (p-1)) ltac:(pose proof (Z.le_min_l x (p-1));lia)) as Hbelow.
  all: try pose proof (H (Z.max x (q+1)) ltac:(pose proof (Z.le_max_l x (q+1));lia)) as Habove.
  all: try pose proof (Z.le_min_r x (p-1)).
  all: try pose proof (Z.le_max_r x (q+1)).
  all: intuition lia.
Qed.

Lemma inormalize_inhabited i : inormalize i=IEmpty \/ exists z, imem (inormalize i) z.
Proof.
  destruct i as [|[l|] [u|]]; cbn [inormalize].
  - auto.
  - destruct (Z.leb_spec l u); [right;exists l;cbn;lia|auto].
  - right. exists l. cbn; intuition lia.
  - right. exists u. cbn; intuition lia.
  - right. exists 0. cbn; tauto.
Qed.

Lemma ileb_normalized i j : interval_le i j -> ileb (inormalize i) (inormalize j)=true.
Proof.
  intro H. destruct (inormalize_inhabited i) as [He|Hnonempty].
  - rewrite He. reflexivity.
  - apply ileb_complete_nonempty; [exact Hnonempty|].
    intros z Hz. apply inormalize_spec,H,inormalize_spec,Hz.
Qed.

Lemma inormalize_valid i : interval_valid (inormalize i).
Proof.
  destruct i as [|[l|] [u|]]; cbn [inormalize interval_valid]; try tauto.
  destruct (Z.leb_spec l u); cbn; tauto.
Qed.

Lemma ineg_exact i z : imem (ineg i) z <-> imem i (-z).
Proof.
  unfold ineg. rewrite <- (inormalize_spec i (-z)).
  destruct (inormalize i) as [|[l|] [u|]]; cbn; lia.
Qed.

Lemma ineg_mono i j : interval_le i j -> interval_le (ineg i) (ineg j).
Proof. intros H z Hz. apply ineg_exact,H,ineg_exact,Hz. Qed.

Lemma iadd_mono i i' j j' :
  interval_le i i' -> interval_le j j' -> interval_le (iadd i j) (iadd i' j').
Proof.
  intros Hi Hj. pose proof (ileb_normalized Hi) as Hii.
  pose proof (ileb_normalized Hj) as Hjj.
  unfold interval_le,iadd. intros z Hz.
  remember (inormalize i) as a in *; remember (inormalize i') as b in *.
  remember (inormalize j) as c in *; remember (inormalize j') as d in *.
  destruct a as [|l u],b as [|l' u'],c as [|p q],d as [|p' q'];
    cbn [iadd_raw imem ileb] in *; try contradiction; try discriminate.
  destruct l,u,l',u',p,q,p',q'; cbn [iadd_raw badd imem lower_le upper_le] in *;
    repeat rewrite Bool.andb_true_iff in *; repeat rewrite Z.leb_le in *; intuition lia.
Qed.

Lemma imul_mono_left i i' j : interval_le i i' -> interval_le (imul i j) (imul i' j).
Proof.
  intro Hi. pose proof (ileb_normalized Hi) as Hii.
  pose proof (inormalize_valid i) as Hvi.
  pose proof (inormalize_valid i') as Hvi'.
  pose proof (inormalize_valid j) as Hvj.
  unfold interval_le,imul. intros z Hz.
  remember (inormalize i) as a in *; remember (inormalize i') as b in *.
  remember (inormalize j) as c in *.
  destruct a as [|l u],b as [|l' u'],c as [|p q];
    cbn [imul_raw imem ileb interval_valid] in *; try contradiction; try discriminate.
  destruct l,u,l',u',p,q; cbn [nonnegative nonpositive interval_valid lower_le upper_le] in *;
    repeat rewrite Bool.andb_true_iff in *; repeat rewrite Z.leb_le in *.
  all: repeat match goal with
    | H : context[Z.leb ?a ?b] |- _ => destruct (Z.leb_spec a b); cbn [imem bmul imin imax] in *; try lia
    | |- context[Z.leb ?a ?b] => destruct (Z.leb_spec a b); cbn [imem bmul imin imax] in *; try lia
    | H : context[Z.eqb ?a ?b] |- _ => destruct (Z.eqb_spec a b); subst; cbn [imem bmul imin imax] in *; try lia
    | |- context[Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); subst; cbn [imem bmul imin imax] in *; try lia
    end.
  all: repeat match goal with
    | H : context[Z.min ?a ?b] |- _ => destruct (Z.min_spec a b) as [[? ->]|[? ->]]
    | |- context[Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->]|[? ->]]
    | H : context[Z.max ?a ?b] |- _ => destruct (Z.max_spec a b) as [[? ->]|[? ->]]
    | |- context[Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->]|[? ->]]
    end; cbn [imem bmul] in *; try (intuition nia).
Qed.

Lemma bmul_comm a b : bmul a b=bmul b a.
Proof. destruct a,b; cbn [bmul]; try reflexivity. f_equal. ring. Qed.

Lemma imin_comm a b : imin a b=imin b a.
Proof. destruct a,b; cbn [imin]; try reflexivity. f_equal. apply Z.min_comm. Qed.

Lemma imul_raw_comm i j : imul_raw i j=imul_raw j i.
Proof.
  destruct i as [|l u],j as [|p q]; cbn [imul_raw]; try reflexivity.
  destruct (nonnegative (IRange l u)), (nonnegative (IRange p q)),
    (nonpositive (IRange l u)), (nonpositive (IRange p q));
    rewrite ?(bmul_comm p l), ?(bmul_comm p u), ?(bmul_comm q l), ?(bmul_comm q u);
    try rewrite (imin_comm (bmul u p) (bmul l q)); reflexivity.
Qed.

Lemma imul_comm i j : imul i j=imul j i.
Proof. apply imul_raw_comm. Qed.

Lemma imul_mono i i' j j' :
  interval_le i i' -> interval_le j j' -> interval_le (imul i j) (imul i' j').
Proof.
  intros Hi Hj. eapply interval_le_trans; [apply imul_mono_left,Hi|].
  rewrite (imul_comm i' j),(imul_comm i' j'). apply imul_mono_left,Hj.
Qed.

Lemma iscale_mono k i j : interval_le i j -> interval_le (iscale k i) (iscale k j).
Proof. intro H. apply imul_mono; [apply interval_le_refl|exact H]. Qed.

Lemma cneg_exact c z : cmem (cneg c) z <-> cmem c (-z).
Proof.
  destruct c; [reflexivity|]. cbn [cneg]. rewrite cnorm_spec.
  split; intros [q Hq]; exists (-q); nia.
Qed.

Lemma cneg_mono c e : congruence_le c e -> congruence_le (cneg c) (cneg e).
Proof. intros H z Hz. apply cneg_exact,H,cneg_exact,Hz. Qed.

Lemma cscale_exact k c z : cmem (cscale k c) z <-> exists x, cmem c x /\ z=k*x.
Proof.
  destruct c as [|d r]; cbn [cscale].
  - split; [contradiction|intros [x [Hx _]];contradiction].
  - rewrite cnorm_spec. split.
    + intros [q Hq]. exists (d*q+r). split; [exists q;reflexivity|nia].
    + intros [x [[q Hq] Hz]]. exists q. nia.
Qed.

Lemma cscale_mono k c e : congruence_le c e -> congruence_le (cscale k c) (cscale k e).
Proof.
  intros H z Hz. apply cscale_exact in Hz. apply cscale_exact.
  destruct Hz as [x [Hx He]]. exists x. split;[apply H,Hx|exact He].
Qed.

Lemma cadd_least d r e s c :
  (forall x y, cmem (Cong d r) x -> cmem (Cong e s) y -> cmem c (x+y)) ->
  congruence_le (cnorm (Z.gcd d e) (r+s)) c.
Proof.
  intros H. assert (H0 : cmem c (r+s)) by (apply H;exists 0;ring).
  assert (H1 : cmem c ((d+r)+s)) by (apply H;[exists 1|exists 0];ring).
  assert (H2 : cmem c (r+(e+s))) by (apply H;[exists 0|exists 1];ring).
  destruct c as [|f t]; [contradiction|].
  destruct H0 as [a Ha],H1 as [b Hb],H2 as [c Hc].
  assert (Hd : (f | d)) by (exists (b-a);nia).
  assert (He : (f | e)) by (exists (c-a);nia).
  destruct (Z.gcd_greatest d e f Hd He) as [g Hg].
  intros z Hz. rewrite cnorm_spec in Hz. destruct Hz as [q Hq].
  exists (q*g+a). rewrite Hq,Hg,Ha. ring.
Qed.

Lemma cadd_mono c c' d d' :
  congruence_le c c' -> congruence_le d d' -> congruence_le (cadd c d) (cadd c' d').
Proof.
  intros Hc Hd. destruct c as [|e r],d as [|f s];
    cbn [cadd]; try (intros z Hz;contradiction).
  apply cadd_least. intros x y Hx Hy. apply cadd_sound; [apply Hc,Hx|apply Hd,Hy].
Qed.

Lemma cmul_least d r e s c :
  (forall x y, cmem (Cong d r) x -> cmem (Cong e s) y -> cmem c (x*y)) ->
  congruence_le (cnorm (Z.gcd (d*e) (Z.gcd (d*s) (e*r))) (r*s)) c.
Proof.
  intros H. assert (H0 : cmem c (r*s)) by (apply H;exists 0;ring).
  assert (H1 : cmem c ((d+r)*s)) by (apply H;[exists 1|exists 0];ring).
  assert (H2 : cmem c (r*(e+s))) by (apply H;[exists 0|exists 1];ring).
  assert (H3 : cmem c ((d+r)*(e+s))) by (apply H;exists 1;ring).
  destruct c as [|f t]; [contradiction|].
  destruct H0 as [a Ha],H1 as [b Hb],H2 as [c Hc],H3 as [h Hh].
  assert (Hds : (f | d*s)) by (exists (b-a);nia).
  assert (Her : (f | e*r)) by (exists (c-a);nia).
  assert (Hde : (f | d*e)) by (exists (h-b-c+a);nia).
  pose proof (Z.gcd_greatest (d*s) (e*r) f Hds Her) as Hinner.
  destruct (Z.gcd_greatest (d*e) (Z.gcd (d*s) (e*r)) f Hde Hinner) as [g Hg].
  intros z Hz. rewrite cnorm_spec in Hz. destruct Hz as [q Hq].
  exists (q*g+a). rewrite Hq,Hg,Ha. ring.
Qed.

Lemma cmul_mono c c' d d' :
  congruence_le c c' -> congruence_le d d' -> congruence_le (cmul c d) (cmul c' d').
Proof.
  intros Hc Hd. destruct c as [|e r],d as [|f s];
    cbn [cmul]; try (intros z Hz;contradiction).
  apply cmul_least. intros x y Hx Hy. apply cmul_sound; [apply Hc,Hx|apply Hd,Hy].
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

Lemma scalar_le_smem a b : scalar_le a b -> forall z, smem a z -> smem b z.
Proof. intros [Hi Hc] z [Hz Hm]. split; [apply Hi,Hz|apply Hc,Hm]. Qed.

Lemma scalar_le_refl a : scalar_le a a. Proof. split;intros z Hz;exact Hz. Qed.

Lemma fvalue_le_refl a : fvalue_le a a. Proof. split;[intros z Hz;exact Hz|apply scalar_le_refl]. Qed.

Lemma fvalue_le_vmem a b : fvalue_le a b -> forall z, vmem a z -> vmem b z.
Proof. intros [Hr Hs] z [Hz Hm]. split; [apply Hr,Hz|eapply scalar_le_smem;eauto]. Qed.

Lemma fscalar_le_top a : scalar_le a stop.
Proof. split;intros z Hz;[split;exact I|apply ctop_sound]. Qed.

Lemma fvalue_le_top a : fvalue_le a vtop.
Proof. split;[intros z Hz;exact I|apply fscalar_le_top]. Qed.

Lemma fvalue_bottom_le a : fvalue_le vbottom a.
Proof. split;[intros z []|split;intros z []]. Qed.

Lemma sadd_mono a a' b b' : scalar_le a a' -> scalar_le b b' -> scalar_le (sadd a b) (sadd a' b').
Proof. intros [Hi Hc] [Hj Hd]. split; [apply iadd_mono|apply cadd_mono];assumption. Qed.

Lemma smul_mono a a' b b' : scalar_le a a' -> scalar_le b b' -> scalar_le (smul a b) (smul a' b').
Proof. intros [Hi Hc] [Hj Hd]. split; [apply imul_mono|apply cmul_mono];assumption. Qed.

Lemma sneg_mono a b : scalar_le a b -> scalar_le (sneg a) (sneg b).
Proof. intros [Hi Hc]. split; [apply ineg_mono|apply cneg_mono];assumption. Qed.

Lemma sscale_mono k a b : scalar_le a b -> scalar_le (sscale k a) (sscale k b).
Proof. intros [Hi Hc]. split; [apply iscale_mono|apply cscale_mono];assumption. Qed.

Lemma vadd_mono a a' b b' : fvalue_le a a' -> fvalue_le b b' -> fvalue_le (vadd a b) (vadd a' b').
Proof. intros [Hr Hs] [Ht Hu]. split; [apply radd_mono|apply sadd_mono];assumption. Qed.

Lemma vmul_mono a a' b b' : fvalue_le a a' -> fvalue_le b b' -> fvalue_le (vmul a b) (vmul a' b').
Proof. intros [Hr Hs] [Ht Hu]. split; [apply rmul_mono|apply smul_mono];assumption. Qed.

Lemma vneg_mono a b : fvalue_le a b -> fvalue_le (vneg a) (vneg b).
Proof. intros [Hr Hs]. split; [apply rneg_mono|apply sneg_mono];assumption. Qed.

Lemma vscale_mono k a b : fvalue_le a b -> fvalue_le (vscale k a) (vscale k b).
Proof.
  intros [Hr Hs]. split; [apply rmul_mono;[intros z Hz;exact Hz|exact Hr]|apply sscale_mono,Hs].
Qed.

Lemma iemptyb_spec i : iemptyb i=true <-> interval_le i IEmpty.
Proof.
  unfold iemptyb. destruct (inormalize_inhabited i) as [He|[z Hz]].
  - rewrite He. split; [|reflexivity]. intros _ w Hw.
    apply inormalize_spec in Hw. rewrite He in Hw. contradiction.
  - destruct (inormalize i) eqn:He; [contradiction|].
    split; [discriminate|]. intro H. exfalso. apply (H z),inormalize_spec. now rewrite He.
Qed.

Lemma cemptyb_spec c : cemptyb c=true <-> congruence_le c CEmpty.
Proof.
  destruct c as [|d r]; cbn [cemptyb].
  - split; [intros _ z H;exact H|reflexivity].
  - split; [discriminate|]. intro H. exfalso. apply (H r). exists 0. ring.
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

Lemma sbottomb_spec s : sbottomb s=true <-> scalar_le s sbottom.
Proof.
  unfold sbottomb. rewrite Bool.andb_true_iff,iemptyb_spec,cemptyb_spec. reflexivity.
Qed.

Lemma scalar_bottom_le s : scalar_le sbottom s.
Proof. split;intros z []. Qed.

Lemma scalar_le_trans a b c : scalar_le a b -> scalar_le b c -> scalar_le a c.
Proof. intros [Hi Hc] [Hj Hd]. split;intros z Hz;[apply Hj,Hi,Hz|apply Hd,Hc,Hz]. Qed.

Lemma fvalue_le_trans a b c : fvalue_le a b -> fvalue_le b c -> fvalue_le a c.
Proof. intros [Hr Hs] [Ht Hu]. split; [intros z Hz;apply Ht,Hr,Hz|eapply scalar_le_trans;eauto]. Qed.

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

Lemma align_lower_bounds d r l : 0 < d -> l <= align_lower d r l < l+d.
Proof. intro Hd. unfold align_lower. pose proof (Z.mod_pos_bound (r-l) d Hd). lia. Qed.

Lemma align_upper_bounds d r u : 0 < d -> u-d < align_upper d r u <= u.
Proof. intro Hd. unfold align_upper. pose proof (Z.mod_pos_bound (u-r) d Hd). lia. Qed.

Lemma align_lower_member d r l : 0 < d -> cmem (Cong d r) (align_lower d r l).
Proof.
  intro Hd. exists (-((r-l)/d)). unfold align_lower.
  pose proof (Z.div_mod (r-l) d ltac:(lia)). nia.
Qed.

Lemma align_upper_member d r u : 0 < d -> cmem (Cong d r) (align_upper d r u).
Proof.
  intro Hd. exists ((u-r)/d). unfold align_upper.
  pose proof (Z.div_mod (u-r) d ltac:(lia)). nia.
Qed.

Lemma align_lower_le d r l z : 0 < d -> l <= z -> cmem (Cong d r) z -> align_lower d r l <= z.
Proof.
  intros Hd Hl [q Hq]. pose proof (align_lower_bounds r l Hd) as Hb.
  destruct (align_lower_member r l Hd) as [k Hk].
  destruct (Z_le_gt_dec (align_lower d r l) z); [lia|].
  assert (q < k) by nia. nia.
Qed.

Lemma align_upper_ge d r u z : 0 < d -> z <= u -> cmem (Cong d r) z -> z <= align_upper d r u.
Proof.
  intros Hd Hu [q Hq]. pose proof (align_upper_bounds r u Hd) as Hb.
  destruct (align_upper_member r u Hd) as [k Hk].
  destruct (Z_le_gt_dec z (align_upper d r u)); [lia|].
  assert (k < q) by nia. nia.
Qed.

Lemma cmem_abs d r z : cmem (Cong (Z.abs d) r) z <-> cmem (Cong d r) z.
Proof.
  destruct (Z_le_gt_dec 0 d).
  - rewrite Z.abs_eq by lia. reflexivity.
  - rewrite Z.abs_neq by lia. split; intros [q Hq]; exists (-q); nia.
Qed.

Lemma bool_value_sound (b : bool) : vmem bool_value (if b then 1 else 0).
Proof.
  destruct b; split.
  - change (In 1 [0;1]). right;left;reflexivity.
  - split; [change (0<=1 /\ 1<=1);lia|apply ctop_sound].
  - change (In 0 [0;1]). left;reflexivity.
  - split; [change (0<=0 /\ 0<=1);lia|apply ctop_sound].
Qed.

Lemma bool_value_const_le (b : bool) : fvalue_le (vconst (if b then 1 else 0)) bool_value.
Proof.
  destruct b; split.
  - intros z Hz. change (In (z mod modulus) [1]) in Hz.
    change (In (z mod modulus) [0;1]). cbn [In] in Hz |- *. tauto.
  - split.
    + intros z Hz. apply iconst_exact in Hz. subst z. cbn. lia.
    + intros z _. apply ctop_sound.
  - intros z Hz. change (In (z mod modulus) [0]) in Hz.
    change (In (z mod modulus) [0;1]). cbn [In] in Hz |- *. tauto.
  - split.
    + intros z Hz. apply iconst_exact in Hz. subst z. cbn. lia.
    + intros z _. apply ctop_sound.
Qed.

Lemma rconst_exact k z : rmem (rconst k) z <-> z mod modulus=k mod modulus.
Proof. cbn [rmem rconst]. split;[intros [H|[]];symmetry;exact H|intro H;left;symmetry;exact H]. Qed.
Lemma cadd_zero_left c z : cmem (cadd (cconst 0) c) z <-> cmem c z.
Proof.
  destruct c as [|d r];[reflexivity|]. cbn [cadd cconst].
  rewrite cnorm_spec,Z.gcd_0_l,Z.add_0_l,cmem_abs. reflexivity.
Qed.
Lemma cadd_zero_right c z : cmem (cadd c (cconst 0)) z <-> cmem c z.
Proof.
  destruct c as [|d r];[reflexivity|]. cbn [cadd cconst].
  rewrite cnorm_spec,Z.gcd_0_r,Z.add_0_r,cmem_abs. reflexivity.
Qed.
Lemma scalar_const_exact n z : smem (sconst n) z <-> z=n.
Proof. split;[intros [Hi Hc];apply iconst_exact,Hi|intro H;subst;apply sconst_sound]. Qed.
Example join_122_124_excludes_123 : ~smem (sjoin (sconst 122) (sconst 124)) 123.
Proof. intro H. apply smemb_spec in H. vm_compute in H. discriminate. Qed.
Example even_scale_excludes_123 s : ~smem (sscale 2 s) 123.
Proof.
  intros [_ Hc]. apply (proj1 (cscale_exact 2 (fc s) 123)) in Hc.
  destruct Hc as [z [Hz He]]. nia.
Qed.
