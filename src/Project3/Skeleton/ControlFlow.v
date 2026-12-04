From DAnalyzer.Project3.Skeleton Require Export Syntax.
Import ListNotations.
Set Implicit Arguments.

(* Definitions. *)

Inductive instruction :=
| ISet (x : string) (e : expr) (next : point)
| IWrite (x : string) (e : expr) (next : point)
| INop (next : point)
| ITest (e : expr) (yes no : point)
| IJump (e : expr).

Definition code := list (point * instruction).

Fixpoint compile c exit : code := match c with
| Assign l x e => [(Normal l, ISet x e exit)]
| Store l x e => [(Normal l, IWrite x e exit)]
| Sequence l a b => (Normal l,INop (Normal (label a))) ::
    compile a (Normal (label b)) ++ compile b exit
| Conditional l e a b =>
    (Normal l,ITest e (Normal (label a)) (Normal (label b))) ::
    compile a exit ++ compile b exit
| Repeat l body g e => (Normal l,INop (Normal (label body))) ::
    (Ghost g,ITest e (Normal (label body)) exit) :: compile body (Ghost g)
| Goto l e => [(Normal l,IJump e)] end.

Fixpoint fetch (p : point) (c : code) := match c with
| [] => None
| (q,i)::cs => if point_eq_dec p q then Some i else fetch p cs end.

Definition points (c : code) := End :: map fst c.

Definition dispatch (c : code) n :=
  match fetch (Normal n) c with Some _ => Normal n | None =>
  match fetch (Ghost n) c with Some _ => Ghost n | None => End end end.

(* Lemmas and theorems. *)

Lemma fetch_in p c i : fetch p c=Some i -> In p (map fst c).
Proof.
  induction c as [|[q j] cs IH]; cbn; [discriminate|].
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
  destruct c; cbn [Syntax.label compile fetch]; match goal with
  | |- context [point_eq_dec ?p ?q] => destruct (point_eq_dec p q)
  end; eauto; contradiction.
Qed.
