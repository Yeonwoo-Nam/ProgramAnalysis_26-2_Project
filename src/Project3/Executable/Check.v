From DAnalyzer.Project3.Executable Require Export Transfer.
From Stdlib Require Import FMapAVL FMapFacts OrderedTypeEx SetoidList.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Module PointKey := PairOrderedType Z_as_OT Z_as_OT.

Module PMap := FMapAVL.Make(PointKey).

Module PF := WFacts_fun PointKey PMap.

Definition point_key p : Z*Z := match p with
| Normal l => (0,l) | Ghost l => (1,l) | End => (2,0) end.

Definition key_point (k : Z*Z) := let '(tag,l):=k in
  if Z.eqb tag 0 then Normal l else if Z.eqb tag 1 then Ghost l else End.

Definition invariant := PMap.t abstract_memory.

Definition lookup_state (i : invariant) p : state := PMap.find (point_key p) i.

Definition put (i : invariant) p a := match a with
| None => PMap.remove (point_key p) i | Some a => PMap.add (point_key p) a i end.

Definition check_invariant w c entry vars i :=
  Memory.leb (initial vars) (lookup_state i entry) &&
  forallb (fun p => forallb (fun q => Memory.leb (snd q) (lookup_state i (fst q)))
    (successors w c p (lookup_state i p))) (points c).

Definition p_forall {A} (f : (Z*Z) -> A -> bool) (m : PMap.t A) :=
  forallb (fun p => f (fst p) (snd p)) (PMap.elements m).

Definition included a b := p_forall (fun k v => Memory.leb (Some v) (PMap.find k b)) a.

(* Lemmas and theorems. *)

Lemma point_key_roundtrip p : key_point (point_key p)=p.
Proof. destruct p;reflexivity. Qed.

Theorem check_invariant_sound w c entry vars i : 1<=w ->
  check_invariant w c entry vars i=true ->
  forall p m, reachable w c entry (p,m) -> gamma (lookup_state i p) m.
Proof.
  intros Hw Hcheck. unfold check_invariant in Hcheck.
  apply Bool.andb_true_iff in Hcheck. destruct Hcheck as [Hinit Hclosed].
  apply inductive_invariant.
  - eapply Memory.leb_sound; [exact Hinit|apply initial_sound].
  - intros p m q n Ha Hstep.
    destruct (@local_simulation w c p (lookup_state i p) m q n Hw Ha Hstep) as [b [Hin Hb]].
    rewrite forallb_forall in Hclosed.
    specialize (Hclosed p (step_source_in Hstep)).
    rewrite forallb_forall in Hclosed. specialize (Hclosed (q,b) Hin).
    eapply Memory.leb_sound; [exact Hclosed|exact Hb].
Qed.

Lemma p_forall_find {A} f (m : PMap.t A) k v :
  p_forall f m=true -> PMap.find k m=Some v -> f k v=true.
Proof.
  intros H Hf. apply PMap.find_2,PMap.elements_1 in Hf.
  apply InA_alt in Hf. destruct Hf as [[[x y] u] [He Hin]].
  destruct k as [a b]. change ((a=x /\ b=y) /\ v=u) in He.
  destruct He as [[-> ->] ->].
  unfold p_forall in H. rewrite forallb_forall in H. exact (H ((x,y),u) Hin).
Qed.
Arguments p_forall_find {A f m k v} _ _.

Lemma p_elements_find {A} (m : PMap.t A) x v :
  PMap.find x m=Some v -> In (x,v) (PMap.elements m).
Proof.
  intro H. apply PMap.find_2,PMap.elements_1 in H.
  apply InA_alt in H. destruct H as [[[a b] u] [He Hin]].
  destruct x as [x y]. change ((x=a /\ y=b) /\ v=u) in He.
  destruct He as [[-> ->] ->]. exact Hin.
Qed.

Lemma included_sound a b : included a b=true -> forall p m, gamma (lookup_state a p) m -> gamma (lookup_state b p) m.
Proof.
  intros H p m Ha. unfold lookup_state in *.
  destruct (PMap.find (point_key p) a) as [v|] eqn:Hv; [|contradiction].
  pose proof (p_forall_find H Hv) as Hle. eapply Memory.leb_sound; [exact Hle|exact Ha].
Qed.
