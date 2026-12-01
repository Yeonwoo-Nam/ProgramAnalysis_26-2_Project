From DAnalyzer.Project3.Executable Require Export Expression.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition exclude_interval i c := match i with
| IEmpty => IEmpty
| IRange l u => IRange
    (match l with Some n => if Z.eqb n c then Some (c+1) else l | None => None end)
    (match u with Some n => if Z.eqb n c then Some (c-1) else u | None => None end)
end.

Definition bound op b c i := match op,b with
| Syntax.Eq,true | Syntax.Ne,false => iconst c
| Syntax.Eq,false | Syntax.Ne,true => exclude_interval i c
| Syntax.Lt,true | Syntax.Ge,false => IRange None (Some (c-1))
| Syntax.Lt,false | Syntax.Ge,true => IRange (Some c) None
| Syntax.Le,true | Syntax.Gt,false => IRange None (Some c)
| Syntax.Le,false | Syntax.Gt,true => IRange (Some (c+1)) None
| _,_ => itop end.

Definition swap op := match op with
| Syntax.Lt => Syntax.Gt | Syntax.Gt => Syntax.Lt
| Syntax.Le => Syntax.Ge | Syntax.Ge => Syntax.Le | _ => op end.

Definition restrict_var a x i := refine_cell a x (integer (Scalar.restrict (numbers (get (env a) x)) i)).

Definition projection op b i := match i with
| IEmpty => IEmpty
| IRange l u => match op,b with
  | Syntax.Eq,true | Syntax.Ne,false => i
  | Syntax.Lt,true | Syntax.Ge,false => IRange None (option_map (fun z => z-1) u)
  | Syntax.Lt,false | Syntax.Ge,true => IRange l None
  | Syntax.Le,true | Syntax.Gt,false => IRange None u
  | Syntax.Le,false | Syntax.Gt,true => IRange (option_map (fun z => z+1) l) None
  | _,_ => itop end end.

Definition difference_bound op b i := bound op b 0 i.

Definition restrict_difference a x y i :=
  let d:=get_pair (relational a) x y in
  AM (env a) (RMap.add (x,y)
    (PairInfo (sum_info d) {|fi:=imeet (fi(diff_info d)) i;fc:=fc(diff_info d)|}) (relational a)).

Definition filter_pair (w : Z) op b a x y :=
  let ax:=numbers (get (env a) x) in let ay:=numbers (get (env a) y) in
  let d:=diff_info (get_pair (relational a) x y) in
  let a':=restrict_difference a x y (difference_bound op b (fi d)) in
  let a'':=restrict_var a' x (projection op b (fi(vs ay))) in
  restrict_var a'' y (projection (swap op) b (fi(vs ax))).

Definition definitely_integer c := negb (may_undef c) &&
  match locations c with [] => true | _ => false end.

Definition reduce_pair a x y :=
  if definitely_integer (get(env a)x) && definitely_integer (get(env a)y) then
    let ix:=fi(vs(numbers(get(env a)x))) in let iy:=fi(vs(numbers(get(env a)y))) in
    let d:=get_pair (relational a) x y in
    let is:=fi(sum_info d) in let id:=fi(diff_info d) in
    let jx:=imeet (iadd is (ineg iy)) (iadd id iy) in
    let jy:=imeet (iadd is (ineg ix)) (iadd ix (ineg id)) in
    restrict_var (restrict_var a x jx) y jy
  else a.

Definition reduce_relations a := fold_left (fun a binding =>
  reduce_pair a (fst(fst binding)) (snd(fst binding))) (RMap.elements (relational a)) a.

Definition filter_rule (w : Z) (e : expr) (b : bool) (a : abstract_memory) := match e with
| Binary op (Var x) (Lit c) => restrict_var a x (bound op b c (fi(vs(numbers(get(env a)x)))))
| Binary op (Lit c) (Var x) => restrict_var a x (bound (swap op) b c (fi(vs(numbers(get(env a)x)))))
| Binary op (Var x) (Var y) => filter_pair w op b a x y
| Var x => restrict_var a x (if b then exclude_interval (fi(vs(numbers(get(env a)x)))) 0 else iconst 0)
| _ => a end.

Definition feasible (b : bool) (n : numeric) := if b then
  match Scalar.single n with Some z => negb (Z.eqb z 0) | None => negb (Scalar.emptyb n) end
  else memb n 0.

Definition filter w e b (a : state) := match a with None => None | Some a =>
  if feasible b (numbers (evaluate w (env a) e)) then normalize (reduce_relations (filter_rule w e b a)) else None end.

(* Lemmas and theorems. *)

Lemma exclude_interval_sound i c z : imem i z -> z<>c -> imem (exclude_interval i c) z.
Proof.
  destruct i as [|[l|] [u|]]; cbn; try tauto;
    repeat match goal with |- context[Z.eqb ?a ?b] => destruct (Z.eqb_spec a b) end;
    cbn; intuition lia.
Qed.

Lemma bound_sound w op b n c i : imem i n -> truth b (binary w op n c) ->
  imem (bound op b c i) n.
Proof.
  intros Hi Ht. destruct op,b; cbn [bound binary truth] in *;
    repeat match goal with H:context[if ?b then _ else _] |- _ => destruct b eqn:? end;
    try (apply exclude_interval_sound; [exact Hi|]);
    cbn [imem iconst itop] in *;
    repeat match goal with
    | H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    | H: Z.eqb _ _ = false |- _ => apply Z.eqb_neq in H
    | H: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
    | H: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in H
    | H: Z.leb _ _ = true |- _ => apply Z.leb_le in H
    | H: Z.leb _ _ = false |- _ => apply Z.leb_gt in H
    end; intuition lia.
Qed.

Lemma bound_right_sound w op b n c i : imem i n -> truth b (binary w op c n) ->
  imem (bound (swap op) b c i) n.
Proof.
  intros Hi Ht. destruct op,b; cbn [bound swap binary truth] in *;
    repeat match goal with H:context[if ?b then _ else _] |- _ => destruct b eqn:? end;
    try (apply exclude_interval_sound; [exact Hi|]);
    cbn [imem iconst itop] in *;
    repeat match goal with
    | H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    | H: Z.eqb _ _ = false |- _ => apply Z.eqb_neq in H
    | H: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
    | H: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in H
    | H: Z.leb _ _ = true |- _ => apply Z.leb_le in H
    | H: Z.leb _ _ = false |- _ => apply Z.leb_gt in H
    end; intuition lia.
Qed.

Lemma restrict_var_sound a m x z i : represents a m -> m x=Some (Int z) -> imem i z ->
  represents (restrict_var a x i) m.
Proof.
  intros H Hx Hi. apply refine_cell_sound; [exact H|]. rewrite Hx.
  apply Scalar.restrict_sound; [|exact Hi].
  pose proof (proj1 H x) as Hn. rewrite Hx in Hn. exact Hn.
Qed.

Lemma restrict_var_reductive a m x i : represents (restrict_var a x i) m -> represents a m.
Proof.
  intros [Hc Hr]. split; [|exact Hr]. intro y.
  specialize (Hc y). change (cell_mem (get (SMap.add x (integer (Scalar.restrict (numbers(get(env a)x)) i)) (env a)) y) (m y)) in Hc.
  destruct (string_dec y x) as [->|Hne].
  - rewrite get_add_same in Hc. destruct (m x) as [[z|l]|]; cbn [cell_mem integer locations may_undef numbers] in Hc;
      try contradiction;try discriminate. apply Scalar.restrict_reductive in Hc. exact Hc.
  - rewrite get_add_other in Hc by assumption. exact Hc.
Qed.

Lemma projection_sound w op b n c i : imem i c -> truth b (binary w op n c) ->
  imem (projection op b i) n.
Proof.
  intros Hi Ht. destruct i as [|[l|] [u|]]; cbn [imem] in Hi; try contradiction;
    destruct op,b; cbn [projection binary truth imem itop option_map] in *;
    repeat match goal with H:context[if ?b then _ else _] |- _ => destruct b eqn:? end;
    repeat match goal with
    | H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    | H: Z.eqb _ _ = false |- _ => apply Z.eqb_neq in H
    | H: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
    | H: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in H
    | H: Z.leb _ _ = true |- _ => apply Z.leb_le in H
    | H: Z.leb _ _ = false |- _ => apply Z.leb_gt in H
    end; intuition lia.
Qed.

Lemma projection_right_sound w op b n c i : imem i c -> truth b (binary w op c n) ->
  imem (projection (swap op) b i) n.
Proof.
  intros Hi Ht. destruct i as [|[l|] [u|]]; cbn [imem] in Hi; try contradiction;
    destruct op,b; cbn [projection swap binary truth imem itop option_map] in *;
    repeat match goal with H:context[if ?b then _ else _] |- _ => destruct b eqn:? end;
    repeat match goal with
    | H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    | H: Z.eqb _ _ = false |- _ => apply Z.eqb_neq in H
    | H: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
    | H: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in H
    | H: Z.leb _ _ = true |- _ => apply Z.leb_le in H
    | H: Z.leb _ _ = false |- _ => apply Z.leb_gt in H
    end; intuition lia.
Qed.

Lemma difference_bound_sound w op b x y i : imem i (x-y) -> truth b (binary w op x y) ->
  imem (difference_bound op b i) (x-y).
Proof.
  intros Hi Ht. destruct op,b; cbn [difference_bound bound binary truth] in *;
    repeat match goal with H:context[if ?b then _ else _] |- _ => destruct b eqn:? end;
    try (apply exclude_interval_sound; [exact Hi|]);
    cbn [imem iconst itop] in *;
    repeat match goal with
    | H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    | H: Z.eqb _ _ = false |- _ => apply Z.eqb_neq in H
    | H: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
    | H: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in H
    | H: Z.leb _ _ = true |- _ => apply Z.leb_le in H
    | H: Z.leb _ _ = false |- _ => apply Z.leb_gt in H
    end; intuition lia.
Qed.

Lemma restrict_difference_sound a m x y u v i : represents a m ->
  m x=Some (Int u) -> m y=Some (Int v) -> imem i (u-v) ->
  represents (restrict_difference a x y i) m.
Proof.
  intros [Hc Hr] Hx Hy Hi. split; [exact Hc|].
  intros p q n k Hp Hq. unfold restrict_difference; cbn [relational].
  unfold get_pair. destruct (PairKey.eq_dec (x,y) (p,q)) as [He|He].
  - change (x=p /\ y=q) in He. destruct He; subst p q.
    rewrite RF.add_eq_o by (split;reflexivity).
    assert (n=u) by congruence. assert (k=v) by congruence. subst n k.
    specialize (Hr x y u v Hx Hy). destruct Hr as [Hs [Hd Hcon]].
    split; [exact Hs|]. split; [apply imeet_spec;auto|exact Hcon].
  - rewrite RF.add_neq_o by exact He. apply Hr; assumption.
Qed.

Lemma restrict_difference_reductive a m x y i : represents (restrict_difference a x y i) m -> represents a m.
Proof.
  intros [Hc Hr]. split;[exact Hc|]. intros p q u v Hp Hq.
  specialize (Hr p q u v Hp Hq). unfold restrict_difference in Hr;cbn [relational] in Hr.
  unfold get_pair in Hr. destruct (PairKey.eq_dec (x,y) (p,q)) as [He|He].
  - change (x=p /\ y=q) in He. destruct He;subst p q.
    rewrite RF.add_eq_o in Hr by (split;reflexivity).
    destruct Hr as [Hs [Hi Hcon]]. apply imeet_spec in Hi. split;[exact Hs|split;tauto].
  - rewrite RF.add_neq_o in Hr by exact He. exact Hr.
Qed.

Lemma filter_pair_sound w op b a m x y u v : represents a m ->
  m x=Some (Int u) -> m y=Some (Int v) -> truth b (binary w op u v) ->
  represents (filter_pair w op b a x y) m.
Proof.
  intros H Hx Hy Ht.
  assert (Hxnum:contains (numbers (get (env a) x)) u) by (specialize (proj1 H x) as Hn;rewrite Hx in Hn;exact Hn).
  assert (Hynum:contains (numbers (get (env a) y)) v) by (specialize (proj1 H y) as Hn;rewrite Hy in Hn;exact Hn).
  unfold filter_pair. apply restrict_var_sound with (z:=v); [|exact Hy|].
  - apply restrict_var_sound with (z:=u); [|exact Hx|].
    + apply restrict_difference_sound with (u:=u) (v:=v); try assumption.
      apply difference_bound_sound with (w:=w) (x:=u) (y:=v); [|exact Ht].
      exact (proj1 (proj2 (proj2 H x y u v Hx Hy))).
    + eapply projection_sound; [exact (proj1 (proj2 Hynum))|exact Ht].
  - eapply projection_right_sound; [exact (proj1 (proj2 Hxnum))|exact Ht].
Qed.

Lemma filter_pair_reductive w op b a m x y : represents (filter_pair w op b a x y) m -> represents a m.
Proof.
  unfold filter_pair. intro H. apply restrict_var_reductive in H.
  apply restrict_var_reductive in H. apply restrict_difference_reductive in H. exact H.
Qed.

Lemma definitely_integer_value c v : definitely_integer c=true -> cell_mem c v ->
  exists z,v=Some (Int z) /\ contains (numbers c) z.
Proof.
  unfold definitely_integer. rewrite Bool.andb_true_iff. intros [Hu Hp] Hv.
  destruct v as [[z|l]|]; [exists z;auto| |].
  - cbn [cell_mem] in Hv. destruct (locations c);[contradiction|discriminate].
  - cbn [cell_mem] in Hv. rewrite Hv in Hu;discriminate.
Qed.
Arguments definitely_integer_value {c v} _ _.

Lemma reduce_pair_sound a m x y : represents a m -> represents (reduce_pair a x y) m.
Proof.
  intro Ha. unfold reduce_pair. destruct (_ && _) eqn:Htest;[|exact Ha].
  apply Bool.andb_true_iff in Htest;destruct Htest as [Hx Hy].
  destruct (definitely_integer_value Hx (proj1 Ha x)) as [u [Hmu Hu]].
  destruct (definitely_integer_value Hy (proj1 Ha y)) as [v [Hmv Hv]].
  pose proof (proj2 Ha x y u v Hmu Hmv) as [[Hs _] [Hd _]].
  pose proof (proj1(proj2 Hu)) as Hix. pose proof (proj1(proj2 Hv)) as Hiy.
  apply restrict_var_sound with (z:=v);[|exact Hmv|].
  - apply restrict_var_sound with (z:=u);[exact Ha|exact Hmu|]. apply imeet_spec;split.
    + replace u with ((u+v)+ -v) by ring. apply iadd_sound;[exact Hs|apply ineg_sound,Hiy].
    + replace u with ((u-v)+v) by ring. apply iadd_sound;assumption.
  - apply imeet_spec;split.
    + replace v with ((u+v)+ -u) by ring. apply iadd_sound;[exact Hs|apply ineg_sound,Hix].
    + replace v with (u + -(u-v)) by ring. apply iadd_sound;[exact Hix|apply ineg_sound,Hd].
Qed.

Lemma reduce_pair_reductive a m x y : represents (reduce_pair a x y) m -> represents a m.
Proof.
  unfold reduce_pair;destruct (_ && _);[|tauto].
  intro H;apply restrict_var_reductive in H;apply restrict_var_reductive in H;exact H.
Qed.

Lemma reduce_relations_sound a m : represents a m -> represents (reduce_relations a) m.
Proof.
  unfold reduce_relations. generalize (RMap.elements (relational a)) as bindings.
  intros bindings;revert a;induction bindings as [|binding bs IH];intros a Ha;cbn [fold_left];[exact Ha|].
  apply IH,reduce_pair_sound,Ha.
Qed.

Lemma reduce_relations_reductive a m : represents (reduce_relations a) m -> represents a m.
Proof.
  unfold reduce_relations. generalize (RMap.elements (relational a)) as bindings.
  intros bindings;revert a;induction bindings as [|binding bs IH];intros a Ha;cbn [fold_left] in Ha;[exact Ha|].
  apply IH in Ha. eapply reduce_pair_reductive;exact Ha.
Qed.

Lemma filter_rule_sound w e b a m z : represents a m -> eval w m e (Int z) -> truth b z ->
  represents (filter_rule w e b a) m.
Proof.
  intros H He Ht. destruct e; cbn [filter_rule]; try exact H.
  - inversion He; subst.
    apply restrict_var_sound with (z:=z); try assumption.
    destruct b; [apply exclude_interval_sound|]; cbn [truth] in Ht.
    + match goal with Hx:m x=Some (Int z) |- _ =>
        pose proof (proj1 H x) as Hn;rewrite Hx in Hn;exact (proj1 (proj2 Hn)) end.
    + exact Ht.
    + subst. apply iconst_sound.
  - destruct e1,e2; cbn [filter_rule]; try exact H;
      inversion He; subst;
      repeat match goal with H:eval _ _ (Var _) _ |- _ => inversion H; clear H; subst end;
      repeat match goal with H:eval _ _ (Lit _) _ |- _ => inversion H; clear H; subst end.
    + apply restrict_var_sound with (z:=y); try assumption.
      eapply bound_right_sound; [|exact Ht].
      match goal with Hx:m ?x=Some (Int y) |- _ =>
        pose proof (proj1 H x) as Hn;rewrite Hx in Hn;exact (proj1 (proj2 Hn)) end.
    + apply restrict_var_sound with (z:=x0); try assumption.
      eapply bound_sound; [|exact Ht].
      match goal with Hx:m ?v=Some (Int x0) |- _ =>
        pose proof (proj1 H v) as Hn;rewrite Hx in Hn;exact (proj1 (proj2 Hn)) end.
    + eapply filter_pair_sound; eauto.
Qed.

Lemma feasible_sound b n z : contains n z -> truth b z -> feasible b n=true.
Proof.
  intros Hn Ht. destruct b; cbn [feasible truth] in *.
  - destruct (Scalar.single n) as [k|] eqn:Hk.
    + assert (z=k) by (eapply Scalar.single_sound;eauto). subst. apply Bool.negb_true_iff,Z.eqb_neq,Ht.
    + destruct (Scalar.emptyb n) eqn:He; [exfalso;eapply Scalar.emptyb_sound;eauto|reflexivity].
  - subst. apply vmemb_spec,Hn.
Qed.

Theorem filter_sound w e b a m z : 1<=w -> gamma a m -> eval w m e (Int z) -> truth b z ->
  gamma (filter w e b a) m.
Proof.
  intros Hw Hm He Ht. destruct a as [a|]; [|contradiction]. unfold filter.
  assert (Hf:feasible b (numbers (evaluate w (env a) e))=true).
  { eapply feasible_sound with (z:=z); [exact (@evaluate_sound w (env a) m e (Int z) Hw (proj1 Hm) He)|exact Ht]. }
  rewrite Hf. apply normalize_sound,reduce_relations_sound. eapply filter_rule_sound; eauto.
Qed.
