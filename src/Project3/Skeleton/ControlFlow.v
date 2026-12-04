From DAnalyzer.Project3.Skeleton Require Export Syntax.
From Stdlib Require Import FMapAVL FMapFacts OrderedTypeEx.
Import ListNotations.
Set Implicit Arguments.

(* Definitions. *)

Inductive instruction :=
| ISet (x : string) (e : expr) (next : point)
| IWrite (x : string) (e : expr) (next : point)
| INop (next : point)
| ITest (e : expr) (yes no : point)
| IJump (e : expr).

Module PointKey := PairOrderedType Z_as_OT Z_as_OT.
Module PMap := FMapAVL.Make(PointKey).
Module PF := WFacts_fun PointKey PMap.

Definition point_key p : Z*Z := match p with
| Normal l => (0,l) | Ghost l => (1,l) | End => (2,0) end.

Definition key_point (k : Z*Z) := let '(tag,l):=k in
  if Z.eqb tag 0 then Normal l else if Z.eqb tag 1 then Ghost l else End.

Lemma point_key_roundtrip p : key_point (point_key p)=p.
Proof. destruct p;reflexivity. Qed.

Lemma point_key_injective p q : point_key p=point_key q -> p=q.
Proof. intro H. apply (f_equal key_point) in H. now rewrite !point_key_roundtrip in H. Qed.

Fixpoint compile_entries c exit : list (point * instruction) := match c with
| Assign l x e => [(Normal l, ISet x e exit)]
| Store l x e => [(Normal l, IWrite x e exit)]
| Sequence l a b => (Normal l,INop (Normal (label a))) ::
    compile_entries a (Normal (label b)) ++ compile_entries b exit
| Conditional l e a b =>
    (Normal l,ITest e (Normal (label a)) (Normal (label b))) ::
    compile_entries a exit ++ compile_entries b exit
| Repeat l body g e => (Normal l,INop (Normal (label body))) ::
    (Ghost g,ITest e (Normal (label body)) exit) :: compile_entries body (Ghost g)
| Goto l e => [(Normal l,IJump e)] end.

Fixpoint fetch_entries (p : point) (c : list (point * instruction)) := match c with
| [] => None
| (q,i)::cs => if point_eq_dec p q then Some i else fetch_entries p cs end.

Definition index_entries (entries : list (point * instruction)) :=
  fold_right (fun '(p,i) index => PMap.add (point_key p) i index)
             (PMap.empty instruction) entries.

Lemma index_entries_spec entries p :
  PMap.find (point_key p) (index_entries entries)=fetch_entries p entries.
Proof.
  induction entries as [|[q i] entries IH];cbn [index_entries fold_right fetch_entries].
  - apply PF.empty_o.
  - destruct (point_eq_dec p q) as [->|Hne].
    + apply PF.add_eq_o;split;reflexivity.
    + rewrite PF.add_neq_o;[exact IH|].
      intros [Htag Hlabel];apply Hne,point_key_injective.
      destruct p,q;cbn in *;congruence.
Qed.

Record code := Code {
  code_entries :> list (point * instruction);
  code_index : PMap.t instruction;
  code_index_correct : forall p,
    PMap.find (point_key p) code_index=fetch_entries p code_entries
}.

Definition compile c exit : code :=
  let entries := compile_entries c exit in
  @Code entries (index_entries entries) (index_entries_spec entries).

Definition fetch (p : point) (c : code) := PMap.find (point_key p) (code_index c).

Lemma fetch_spec p c : fetch p c = fetch_entries p c.
Proof. apply code_index_correct. Qed.

Definition points (c : code) := End :: map fst c.

Definition dispatch (c : code) n :=
  match fetch (Normal n) c with Some _ => Normal n | None =>
  match fetch (Ghost n) c with Some _ => Ghost n | None => End end end.

Fixpoint unique_Z_from (seen : PMap.t unit) xs := match xs with
| [] => true
| x::xs =>
    let key := point_key (Normal x) in
    negb (PMap.mem key seen) && unique_Z_from (PMap.add key tt seen) xs
end.

Definition unique_Z xs := unique_Z_from (PMap.empty unit) xs.

Definition validate w c :=
  let ls := labels c in
  supported_width w && unique_Z ls &&
  forallb (fun l => Z.ltb 0 l && wordb w l) ls && valid_literals w c.

(* Lemmas and theorems. *)

Lemma unique_Z_from_spec seen xs :
  unique_Z_from seen xs=true <->
  NoDup xs /\ (forall x, In x xs -> PMap.mem (point_key (Normal x)) seen=false).
Proof.
  revert seen; induction xs as [|x xs IH]; intro seen; cbn [unique_Z_from In].
  - split; [intro; split; [constructor|tauto]|reflexivity].
  - rewrite Bool.andb_true_iff, Bool.negb_true_iff, IH.
    assert (Hadded:PMap.mem (point_key (Normal x))
      (PMap.add (point_key (Normal x)) tt seen)=true).
    { apply PF.add_eq_b; split; reflexivity. }
    split.
    + intros [Hx [Hnd Htail]]; split.
      * constructor; [intro Hin; specialize (Htail x Hin); congruence|exact Hnd].
      * intros y [<-|Hin]; [exact Hx|].
        destruct (Z.eq_dec x y) as [<-|Hne]; [exact Hx|].
        specialize (Htail y Hin). rewrite PF.add_neq_b in Htail;
          [exact Htail|intros [_ Heq]; cbn in Heq; congruence].
    + intros [Hnd Hnone]. inversion Hnd as [|? ? Hnot Htail]; subst.
      split; [apply Hnone; left; reflexivity|split; [exact Htail|]].
      intros y Hy. rewrite PF.add_neq_b by (intros [_ Heq]; cbn in Heq; subst y; contradiction).
      apply Hnone; right; exact Hy.
Qed.

Lemma unique_Z_spec xs : unique_Z xs=true <-> NoDup xs.
Proof.
  unfold unique_Z; rewrite unique_Z_from_spec.
  split; [tauto|]. intro H; split; [exact H|intros; apply PF.empty_a].
Qed.

Lemma fetch_in p c i : fetch p c=Some i -> In p (map fst c).
Proof.
  rewrite fetch_spec. generalize (code_entries c).
  induction l as [|[q j] cs IH]; cbn; [discriminate|].
  destruct (point_eq_dec p q); intros H; [subst;auto|right;apply IH,H].
Qed.

Lemma dispatch_in c n : In (dispatch c n) (points c).
Proof.
  unfold dispatch,points. destruct (fetch (Normal n) c) eqn:H.
  - right. eapply fetch_in; eauto.
  - destruct (fetch (Ghost n) c) eqn:G; [right;eapply fetch_in;eauto|left;reflexivity].
Qed.

Lemma compile_has_entry c exit : exists i, fetch (Normal (label c)) (compile c exit)=Some i.
Proof.
  setoid_rewrite fetch_spec.
  destruct c; cbn [Syntax.label compile code_entries compile_entries fetch_entries]; match goal with
  | |- context [point_eq_dec ?p ?q] => destruct (point_eq_dec p q)
  end; eauto; contradiction.
Qed.
