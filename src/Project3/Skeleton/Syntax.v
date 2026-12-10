From Stdlib Require Export ZArith String List Bool Lia.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Inductive binop := Eq | Lt | Gt | Ne | Le | Ge | Add | Sub | Mul.

Inductive expr :=
| Lit (n : Z) | Var (x : string) | Addr (x : string) | Deref (x : string)
| Input | Neg (e : expr) | Pos (e : expr) | Binary (op : binop) (a b : expr).

Inductive cmd :=
| Assign (label : Z) (x : string) (e : expr)
| Store (label : Z) (x : string) (e : expr)
| Sequence (label : Z) (a b : cmd)
| Conditional (label : Z) (e : expr) (a b : cmd)
| Repeat (label : Z) (body : cmd) (ghost : Z) (e : expr)
| Goto (label : Z) (e : expr).

Definition label c := match c with
| Assign l _ _ | Store l _ _ | Sequence l _ _ | Conditional l _ _ _
| Repeat l _ _ _ | Goto l _ => l end.

Inductive point := Normal (l : Z) | Ghost (l : Z) | End.

Definition point_eq_dec : forall p q : point, {p=q}+{p<>q}.
Proof. decide equality; apply Z.eq_dec. Defined.

Definition point_eqb p q := if point_eq_dec p q then true else false.

Fixpoint variables_expr e := match e with
| Lit _ | Input => [] | Var x | Addr x | Deref x => [x]
| Neg a | Pos a => variables_expr a
| Binary _ a b => variables_expr a ++ variables_expr b end.

Fixpoint variables_cmd c := match c with
| Assign _ x e | Store _ x e => x :: variables_expr e
| Sequence _ a b => variables_cmd a ++ variables_cmd b
| Conditional _ e a b => variables_expr e ++ variables_cmd a ++ variables_cmd b
| Repeat _ a _ e => variables_cmd a ++ variables_expr e
| Goto _ e => variables_expr e end.

Definition variables c := nodup string_dec (variables_cmd c).

Fixpoint labels c := label c :: match c with
| Sequence _ a b | Conditional _ _ a b => labels a ++ labels b
| Repeat _ a g _ => g :: labels a | _ => [] end.

Definition half (w : Z) := 2 ^ (w-1).

(* Width zero selects mathematical integers. Positive widths retain the
   original machine-integer semantics. *)
Definition exact_width : Z := 0.

Definition exact_integers w := Z.eqb w exact_width.

Definition word (w z : Z) := w = exact_width \/ -half w <= z < half w.

Definition wordb w z := exact_integers w || (Z.leb (-half w) z && Z.ltb z (half w)).

Definition wrap w z :=
  if exact_integers w then z else (z + half w) mod (2 * half w) - half w.

Definition supported_width w := exact_integers w || (Z.eqb w 31 || Z.eqb w 63).

Fixpoint valid_expr w e := match e with
| Lit z => wordb w z | Var _ | Addr _ | Deref _ | Input => true
| Neg a | Pos a => valid_expr w a
| Binary _ a b => valid_expr w a && valid_expr w b end.

Fixpoint valid_literals w c := match c with
| Assign _ _ e | Store _ _ e | Goto _ e => valid_expr w e
| Sequence _ a b => valid_literals w a && valid_literals w b
| Conditional _ e a b => valid_expr w e && valid_literals w a && valid_literals w b
| Repeat _ a _ e => valid_literals w a && valid_expr w e end.

(* Lemmas and theorems. *)

Lemma point_eqb_spec p q : point_eqb p q=true <-> p=q.
Proof. unfold point_eqb. destruct (point_eq_dec p q); intuition discriminate. Qed.

Lemma half_positive w : 1 <= w -> 0 < half w.
Proof. intro H. unfold half. apply Z.pow_pos_nonneg; lia. Qed.

Lemma wordb_spec w z : wordb w z=true <-> word w z.
Proof.
  unfold wordb,word,exact_integers.
  rewrite Bool.orb_true_iff,Bool.andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt. tauto.
Qed.

Lemma wrap_word w z : 0 <= w -> word w (wrap w z).
Proof.
  intro H. unfold wrap,word,exact_integers.
  destruct (Z.eqb_spec w exact_width); [now left|right].
  unfold exact_width in *. assert (Hw:1<=w) by lia.
  pose proof (half_positive Hw) as Hp.
  pose proof (Z.mod_pos_bound (z+half w) (2*half w) ltac:(lia)).
  lia.
Qed.

Lemma wrap_small w z : word w z -> wrap w z=z.
Proof.
  unfold word,wrap,exact_integers.
  destruct (Z.eqb_spec w exact_width); [reflexivity|].
  intros [H|H]; [contradiction|]. rewrite Z.mod_small by lia. lia.
Qed.
