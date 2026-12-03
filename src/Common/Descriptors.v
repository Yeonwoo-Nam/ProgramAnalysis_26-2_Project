(* Shared executable scalar descriptors and their constructive semantics. *)
From DAnalyzer.Common Require Export InputRange Residues.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

Inductive FInterval := IEmpty | IRange (lower upper : option Z).

Definition imem (i : FInterval) (z : Z) : Prop :=
  match i with IEmpty => False | IRange l u =>
    (match l with None => True | Some x => x <= z end) /\
    (match u with None => True | Some x => z <= x end) end.

Definition itop := IRange None None.

Definition inormalize i := match i with
  | IRange (Some l) (Some u) => if Z.leb l u then i else IEmpty
  | _ => i end.

Definition imemb i z : bool := match i with IEmpty => false | IRange l u =>
  (match l with None => true | Some x => Z.leb x z end) &&
  (match u with None => true | Some x => Z.leb z x end) end.

Definition lower_le a b := match a,b with
  | None,_ => true | Some _,None => false | Some x,Some y => Z.leb x y end.

Definition upper_le a b := match a,b with
  | _,None => true | None,Some _ => false | Some x,Some y => Z.leb x y end.

Definition ileb i j := match i,j with
  | IEmpty,_ => true | _,IEmpty => false
  | IRange l u,IRange l' u' => lower_le l' l && upper_le u u' end.

Inductive FCongruence := CEmpty | Cong (step offset : Z).

Definition cmem c z := match c with CEmpty => False | Cong d r => exists q, z=d*q+r end.

Definition cnorm d r :=
  let g := Z.abs d in Cong g (if Z.eqb g 0 then r else r mod g).

Definition cnormalize c := match c with CEmpty => CEmpty | Cong d r => cnorm d r end.

Definition ctop := Cong 1 0.

Definition dividesb d z := if Z.eqb d 0 then Z.eqb z 0 else Z.eqb (z mod d) 0.

Definition cmemb c z := match c with CEmpty => false | Cong d r => dividesb d (z-r) end.

Definition cleb c c' := match c,c' with
  | CEmpty,_ => true | _,CEmpty => false
  | Cong d r,Cong e s => dividesb e d && dividesb e (r-s) end.

Record Scalar := { fi : FInterval; fc : FCongruence }.

Definition smem s z := imem (fi s) z /\ cmem (fc s) z.

Definition sbottom := {|fi:=IEmpty;fc:=CEmpty|}.

Definition stop := {|fi:=itop;fc:=ctop|}.

Definition smemb a z := imemb (fi a) z && cmemb (fc a) z.

Definition sleb a b := ileb (fi a) (fi b) && cleb (fc a) (fc b).

Record FValue := { vr : Residues; vs : Scalar }.

Definition vmem v z := rmem (vr v) z /\ smem (vs v) z.

Definition vbottom := {|vr:=RSet [];vs:=sbottom|}.

Definition vtop := {|vr:=RAll;vs:=stop|}.

Definition input_interval := IRange (Some input_lower) (Some input_upper).

Definition input_value := {|vr:=RAll;vs:={|fi:=input_interval;fc:=ctop|}|}.

Definition vmemb a z := rmemb (vr a) z && smemb (vs a) z.

Definition iemptyb i := match inormalize i with IEmpty => true | _ => false end.

Definition cemptyb c := match c with CEmpty => true | _ => false end.

Definition sbottomb s := iemptyb (fi s) && cemptyb (fc s).

Definition interval_le i j := forall z, imem i z -> imem j z.

Definition congruence_le c e := forall z, cmem c z -> cmem e z.

Definition scalar_le a b := interval_le (fi a) (fi b) /\ congruence_le (fc a) (fc b).

Definition fvalue_le a b := residues_le (vr a) (vr b) /\ scalar_le (vs a) (vs b).

Definition interval_valid i := match i with
  | IRange (Some l) (Some u) => l<=u | _ => True end.


Definition congruence_valid c := match c with
  | CEmpty => True
  | Cong d r => 0<=d /\ (d=0 \/ 0<=r<d)
  end.

Lemma cmem_divide d r z : cmem (Cong d r) z <-> (d | z-r).
Proof. unfold cmem, Z.divide. split; intros [q H]; exists q; nia. Qed.

Lemma cnorm_spec d r z : cmem (cnorm d r) z <-> cmem (Cong d r) z.
Proof.
  unfold cnorm. destruct (Z.eqb_spec (Z.abs d) 0) as [Hz|Hz].
  - assert (d=0) by (apply Z.abs_0_iff;exact Hz). subst. reflexivity.
  - rewrite !cmem_divide, <- (Z.divide_abs_l d (z-r)).
    pose proof (Z.div_mod r (Z.abs d) Hz).
    split; intros [q Hq]; [exists (q-r/Z.abs d)|exists (q+r/Z.abs d)]; nia.
Qed.


Lemma cnorm_valid d r : congruence_valid (cnorm d r).
Proof.
  unfold cnorm. destruct (Z.eqb_spec (Z.abs d) 0) as [Hz|Hz].
  - cbn. split;[apply Z.abs_nonneg|left;exact Hz].
  - split;[apply Z.abs_nonneg|right]. apply Z.mod_pos_bound.
    pose proof (Z.abs_nonneg d). lia.
Qed.
