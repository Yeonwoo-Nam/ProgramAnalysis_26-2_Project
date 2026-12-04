From Stdlib Require Export List ZArith String.
Import ListNotations.
Set Implicit Arguments.
Local Open Scope list_scope.

Definition Var := string.

Inductive expr :=
| EInt (n : Z) | EAdd (a b : expr) | EMul (a b : expr)
| ENeg (a : expr) | ELt (a b : expr)
| EVar (x : Var) | EDeref (x : Var) | EAddr (x : Var) | ERead.

(* Derived expressions expand into the core syntax. Integers are unbounded,
   so [a <= b] can be written [a < b + 1]. *)
Definition ESub (a b : expr) : expr := EAdd a (ENeg b).
Definition ELe (a b : expr) : expr := ELt a (EAdd b (EInt 1)).
Definition EGt (a b : expr) : expr := ELt b a.
Definition EGe (a b : expr) : expr := ELe b a.
Definition EEq (a b : expr) : expr := EMul (ELe a b) (ELe b a).
Definition ENeq (a b : expr) : expr := EAdd (ELt a b) (ELt b a).

(* Equality and inequality duplicate their operands. Their usual 0/1 meaning
   requires each operand to have a unique value in the current memory (in
   particular, expressions without ERead). Every copied ERead is independent;
   ENeq can then also return 2. These are textual abbreviations, without sharing
   or short-circuiting. *)
Declare Scope expr_scope.
Delimit Scope expr_scope with expr.
Bind Scope expr_scope with expr.
Infix "+" := EAdd : expr_scope.
Infix "*" := EMul : expr_scope.
Notation "- a" := (ENeg a) : expr_scope.
Infix "-" := ESub : expr_scope.
Infix "<" := ELt : expr_scope.
Infix "<=" := ELe : expr_scope.
Infix ">" := EGt : expr_scope.
Infix ">=" := EGe : expr_scope.
Infix "=" := EEq : expr_scope.
Infix "<>" := ENeq : expr_scope.

Inductive cmd :=
| CAssign (l : nat) (x : Var) (e : expr)
| CStore (l : nat) (x : Var) (e : expr)
| CSeq (l : nat) (a b : cmd)
| CIf (l : nat) (e : expr) (a b : cmd)
| CRepeat (l : nat) (body : cmd) (e : expr)
| CGoto (l : nat) (e : expr).

(* Each node owns a unique label. For repeat this is the test after the body. *)
Definition node_label (c : cmd) : nat :=
  match c with
  | CAssign l _ _ | CStore l _ _ | CSeq l _ _
  | CIf l _ _ _ | CRepeat l _ _ | CGoto l _ => l
  end.
(* Executing a repeat starts at its body, including when repeats are nested. *)
Fixpoint label (c : cmd) : nat :=
  match c with
  | CRepeat _ body _ => label body
  | _ => node_label c
  end.
Fixpoint commands (c : cmd) : list (cmd) :=
  c :: match c with
       | CSeq _ a b | CIf _ _ a b => commands a ++ commands b
       | CRepeat _ b _ => commands b
       | _ => [] end.
Definition labels (c : cmd) := map node_label (commands c).

(* A program is a syntax tree whose command labels are globally unique. *)
Record Program := {
  root : cmd;
  unique_labels : NoDup (labels root)
}.

Lemma command_self (c : cmd) : In c (commands c).
Proof. destruct c; simpl; auto. Qed.
Lemma entry_node (c : cmd) :
  exists d, In d (commands c) /\ node_label d = label c.
Proof.
  induction c; try (eexists; split; [apply command_self|reflexivity]).
  destruct IHc as [d [Hd Hl]]. exists d. split; [simpl; auto|exact Hl].
Qed.
Lemma commands_trans (small mid whole : cmd) :
  In small (commands mid) -> In mid (commands whole) -> In small (commands whole).
Proof.
  revert small mid. induction whole; intros small mid Ha Hb; simpl in Hb;
    destruct Hb as [<-|Hb]; try exact Ha; try contradiction.
  - simpl. right. apply in_app_iff in Hb. apply in_app_iff.
    destruct Hb; [left; eapply IHwhole1|right; eapply IHwhole2]; eauto.
  - simpl. right. apply in_app_iff in Hb. apply in_app_iff.
    destruct Hb; [left; eapply IHwhole1|right; eapply IHwhole2]; eauto.
  - simpl. right. eapply IHwhole; eauto.
Qed.
Fixpoint expr_vars (e : expr) : list Var :=
  match e with
  | EInt _ | ERead => []
  | EVar x | EDeref x | EAddr x => [x]
  | ENeg a => expr_vars a
  | EAdd a b | EMul a b | ELt a b => expr_vars a ++ expr_vars b
  end.
Fixpoint cmd_vars (c : cmd) : list Var :=
  match c with
  | CAssign _ x e | CStore _ x e => x :: expr_vars e
  | CSeq _ a b => cmd_vars a ++ cmd_vars b
  | CIf _ e a b => expr_vars e ++ cmd_vars a ++ cmd_vars b
  | CRepeat _ b e => cmd_vars b ++ expr_vars e
  | CGoto _ e => expr_vars e
  end.

Inductive point := Halt | At (l : nat).
Definition point_eq_dec : forall p q : point, {p = q} + {p <> q}.
Proof. decide equality; apply Nat.eq_dec. Defined.
