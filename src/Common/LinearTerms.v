From Stdlib Require Import List String ZArith Lia Ring.
Import ListNotations.
Open Scope Z_scope.

Definition Terms := list (string * Z).

Fixpoint add_term x k (ts : Terms) := match ts with
  | [] => if Z.eqb k 0 then [] else [(x,k)] | (y,j)::ts =>
    if string_dec x y then
      if Z.eqb (k+j) 0 then ts else (y,k+j)::ts
    else (y,j)::add_term x k ts end.

Fixpoint merge_terms (ts us : Terms) := match ts with
  | [] => us | (x,k)::ts => add_term x k (merge_terms ts us) end.

Definition scale_terms k (ts : Terms) :=
  if Z.eqb k 0 then [] else map (fun p => (fst p,k*snd p)) ts.

Fixpoint linear_sum (value_at : string -> Z) (ts : Terms) :=
  match ts with
  | [] => 0
  | (x,k)::ts => k * value_at x + linear_sum value_at ts
  end.

Lemma add_term_sum value_at ts x k :
  linear_sum value_at (add_term x k ts) = k * value_at x + linear_sum value_at ts.
Proof.
  induction ts as [|[y j] ts IH]; cbn.
  - destruct (Z.eqb_spec k 0); subst; cbn; ring.
  - destruct (string_dec x y); subst; cbn; rewrite ?IH; try ring.
    destruct (Z.eqb_spec (k+j) 0); cbn; nia.
Qed.

Lemma merge_terms_sum value_at ts us :
  linear_sum value_at (merge_terms ts us) = linear_sum value_at ts + linear_sum value_at us.
Proof. induction ts as [|[x k] ts IH]; cbn; [ring|]. rewrite add_term_sum,IH. ring. Qed.

Lemma scale_terms_sum value_at k ts :
  linear_sum value_at (scale_terms k ts) = k * linear_sum value_at ts.
Proof.
  unfold scale_terms. destruct (Z.eqb_spec k 0); subst; [cbn;ring|].
  induction ts as [|[x j] ts IH]; cbn; [ring|]. rewrite IH. ring.
Qed.
