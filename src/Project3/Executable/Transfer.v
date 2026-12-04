From DAnalyzer.Project3.Executable Require Export Backward.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition numeric_pair (a : cells) x y :=
  let nx:=numbers (get a x) in let ny:=numbers (get a y) in
  PairInfo (vs(Scalar.add nx ny)) (vs(Scalar.add nx (Scalar.neg ny))).

Definition mathematical_pair a x y := if string_dec x y then
  PairInfo (vs(Scalar.mul (constant 2) (numbers(get(env a)x)))) (sconst 0)
  else get_pair (relational a) x y.

Definition renamed target source x := if string_dec x target then source else x.

Definition self_offset target e :=
  match e with
  | Binary Add (Var x) (Lit k) | Binary Add (Lit k) (Var x) =>
      if string_dec x target then Some k else None
  | Binary Sub (Var x) (Lit k) => if string_dec x target then Some (-k) else None
  | _ => None
  end.

Definition checked_offset w (a : cells) target e :=
  match self_offset target e with
  | Some delta =>
      let i := fi (vs (numbers (get a target))) in
      if ileb (iadd i (iconst delta)) (word_interval w) then Some delta else None
  | None => None
  end.

Definition offset_for target delta x := if string_dec x target then delta else 0.

(* Keep the tighter bounds from the translated relation and the new operands. *)
Definition refine_shift old fresh delta :=
  let shifted := sadd old (sconst delta) in
  {| fi := imeet (fi fresh) (fi shifted);
     fc := if cleb (fc shifted) (fc fresh) then fc shifted else fc fresh |}.

Definition shifted_pair target delta x y old fresh :=
  let dx := offset_for target delta x in
  let dy := offset_for target delta y in
  PairInfo (refine_shift (sum_info old) (sum_info fresh) (dx+dy))
           (refine_shift (diff_info old) (diff_info fresh) (dx-dy)).

Definition post_pair a target e av offset (k : string*string) old :=
  let '(x,y):=k in
  if string_mem target [x;y] then
    match e with
    | Var source => mathematical_pair a (renamed target source x) (renamed target source y)
    | _ =>
        let fresh := numeric_pair (SMap.add target av (env a)) x y in
        match offset with
        | Some delta => shifted_pair target delta x y old fresh
        | None => fresh
        end
    end
  else old.

Definition assign_memory w a x e :=
  let av:=evaluate w (env a) e in
  let offset := checked_offset w (env a) x e in
  AM (SMap.add x av (env a)) (RMap.mapi (post_pair a x e av offset) (relational a)).

Definition assign w (a : state) x e := match a with
| None => None | Some a => normalize (assign_memory w a x e) end.

Definition store w a x e := match a with None => None | Some m =>
  fold_right Memory.join None (map (fun y => assign w a y e) (locations (get (env m) x))) end.

Definition target w e p a := match p with
| End => a | Normal l | Ghost l => Backward.filter w (Binary Syntax.Eq e (Lit l)) true a end.

Definition jump_destinations c e := match e with
| Lit l => [dispatch c l] | _ => points c end.

Definition jump_target w e p a := match e with
| Lit _ => a | _ => target w e p a end.

Definition successors w c p a : list (point*state) := match fetch p c with
| None => []
| Some (ISet x e q) => [(q,assign w a x e)]
| Some (IWrite x e q) => [(q,store w a x e)]
| Some (INop q) => [(q,a)]
| Some (ITest e yes no) => [(yes,Backward.filter w e true a);(no,Backward.filter w e false a)]
| Some (IJump e) => map (fun q => (q,jump_target w e q a)) (jump_destinations c e)
end.

(* Lemmas and theorems. *)

Lemma numeric_pair_sound a m x y u v : cells_mem a m ->
  m x=Some (Int u) -> m y=Some (Int v) -> pair_mem (numeric_pair a x y) u v.
Proof.
  intros H Hx Hy. pose proof (H x) as Hu; pose proof (H y) as Hv.
  rewrite Hx in Hu. rewrite Hy in Hv. split.
  - exact (proj2 (Scalar.add_sound Hu Hv)).
  - replace (u-v) with (u + -v) by ring.
    exact (proj2 (Scalar.add_sound Hu (Scalar.neg_sound Hv))).
Qed.

Lemma mathematical_pair_sound a m x y u v : represents a m ->
  m x=Some (Int u) -> m y=Some (Int v) -> pair_mem (mathematical_pair a x y) u v.
Proof.
  intros H Hx Hy. unfold mathematical_pair. destruct (string_dec x y) as [->|Hne].
  - assert (u=v) by congruence. subst v. split.
    + replace (u+u) with (2*u) by ring.
      pose proof (proj1 H y) as Hn. rewrite Hx in Hn.
      exact (proj2 (Scalar.mul_sound (vconst_sound 2) Hn)).
    + replace (u-u) with 0 by ring. apply sconst_sound.
  - apply (proj2 H);assumption.
Qed.

Lemma copied_lookup m target source v x : m source=Some v ->
  update m target v x=m (renamed target source x).
Proof.
  intro H. unfold update,renamed. destruct (string_dec x target); [exact (eq_sym H)|reflexivity].
Qed.

Lemma self_offset_sound w m target e v delta :
  self_offset target e=Some delta -> eval w m e v ->
  exists z, m target=Some (Int z) /\ v=Int (wrap w (z+delta)).
Proof.
  intros Hoffset He.
  destruct e as [| | | | | | |op lhs rhs]; try discriminate.
  destruct op; try discriminate;
    destruct lhs; try discriminate;
    destruct rhs; cbn [self_offset] in Hoffset; try discriminate;
    match type of Hoffset with
    | (if string_dec ?x target then _ else None)=_ =>
        destruct (string_dec x target) as [->|?]; [inversion Hoffset; subst|discriminate]
    end;
    inversion He; subst;
    match goal with H : eval _ _ (Var _) _ |- _ => inversion H; subst end;
    match goal with H : eval _ _ (Lit _) _ |- _ => inversion H; subst end.
  all: (eexists; split; [eassumption|cbn [binary]; f_equal; f_equal; lia]).
Qed.

Lemma checked_offset_sound w a m target e v delta :
  checked_offset w a target e=Some delta -> cells_mem a m -> eval w m e v ->
  exists z, m target=Some (Int z) /\ v=Int (z+delta).
Proof.
  unfold checked_offset.
  destruct (self_offset target e) as [d|] eqn:Hd; try discriminate.
  destruct (ileb (iadd (fi (vs (numbers (get a target)))) (iconst d))
                 (word_interval w)) eqn:Hfit; try discriminate.
  intros Hoff Ha He. inversion Hoff; subst d.
  destruct (@self_offset_sound w m target e v delta Hd He) as [z [Hz ->]].
  exists z; split; [exact Hz|].
  f_equal. apply wrap_small, word_interval_spec.
  eapply ileb_sound; [exact Hfit|].
  pose proof (Ha target) as Hcell. rewrite Hz in Hcell.
  apply iadd_sound; [exact (proj1 (proj2 Hcell))|apply iconst_sound].
Qed.

Lemma inverse_shift_lookup m target x z delta u :
  m target=Some (Int z) -> update m target (Int (z+delta)) x=Some (Int u) ->
  m x=Some (Int (u-offset_for target delta x)).
Proof.
  unfold offset_for. destruct (string_dec x target) as [->|Hne].
  - rewrite update_same. intros Hz Hu. inversion Hu; subst u.
    replace (z+delta-delta) with z by ring. exact Hz.
  - rewrite update_other by exact Hne. intros _ Hu.
    replace (u-0) with u by ring. exact Hu.
Qed.

Lemma refine_shift_sound old fresh delta n :
  smem old n -> smem fresh (n+delta) -> smem (refine_shift old fresh delta) (n+delta).
Proof.
  intros Hold Hfresh.
  pose proof (sadd_sound Hold (sconst_sound delta)) as Hshift.
  split.
  - apply imeet_spec. exact (conj (proj1 Hfresh) (proj1 Hshift)).
  - cbn [refine_shift fc]. destruct (cleb _ _);
      [exact (proj2 Hshift)|exact (proj2 Hfresh)].
Qed.

Lemma shifted_pair_sound target delta x y old fresh u v :
  pair_mem old (u-offset_for target delta x) (v-offset_for target delta y) ->
  pair_mem fresh u v -> pair_mem (shifted_pair target delta x y old fresh) u v.
Proof.
  unfold shifted_pair. set (dx := offset_for target delta x).
  set (dy := offset_for target delta y).
  intros [Hsum Hdiff] [Hfs Hfd]. split.
  - pose proof (@refine_shift_sound (sum_info old) (sum_info fresh) (dx+dy)
      (u-dx+(v-dy)) Hsum) as H.
    replace (u-dx+(v-dy)+(dx+dy)) with (u+v) in H by ring. exact (H Hfs).
  - pose proof (@refine_shift_sound (diff_info old) (diff_info fresh) (dx-dy)
      (u-dx-(v-dy)) Hdiff) as H.
    replace (u-dx-(v-dy)+(dx-dy)) with (u-v) in H by ring. exact (H Hfd).
Qed.

Lemma post_pair_sound w a m target e av offset v x y old :
  checked_offset w (env a) target e=offset ->
  represents a m -> eval w m e v -> cell_mem av (Some v) ->
  (forall u t, m x=Some (Int u) -> m y=Some (Int t) -> pair_mem old u t) ->
  forall u t, update m target v x=Some (Int u) -> update m target v y=Some (Int t) ->
  pair_mem (post_pair a target e av offset (x,y) old) u t.
Proof.
  intros Hoff Ha He Hav Hold u t Hx Hy. unfold post_pair.
  pose proof (@numeric_pair_sound _ (update m target v) x y u t
    (@cells_set_sound (env a) m target av v (proj1 Ha) Hav) Hx Hy) as Hfresh.
  destruct (string_mem target [x;y]) eqn:Htarget.
  - assert (Hshift:forall delta, offset=Some delta ->
        pair_mem (shifted_pair target delta x y old (numeric_pair (SMap.add target av (env a)) x y)) u t).
    { intros delta Hdelta. rewrite Hdelta in Hoff.
      destruct (@checked_offset_sound w (env a) m target e v delta Hoff (proj1 Ha) He)
        as [z [Hz ->]].
      apply shifted_pair_sound; [apply Hold; eapply inverse_shift_lookup; eassumption|exact Hfresh]. }
    destruct e as [|source| | | | | |]; try (destruct offset; [apply Hshift; reflexivity|exact Hfresh]).
    inversion He; subst. rewrite (@copied_lookup m target source v x H0) in Hx.
    rewrite (@copied_lookup m target source v y H0) in Hy.
    eapply mathematical_pair_sound; eauto.
  - assert (Hne:target<>x /\ target<>y).
    { unfold string_mem in Htarget. destruct (in_dec string_dec target [x;y]); [discriminate|]. cbn in n;intuition congruence. }
    rewrite update_other in Hx by (intuition congruence). rewrite update_other in Hy by (intuition congruence).
    apply Hold; assumption.
Qed.

Lemma assign_memory_sound w a m x e v : 1<=w -> represents a m -> eval w m e v ->
  represents (assign_memory w a x e) (update m x v).
Proof.
  intros Hw Ha He. assert (Hav:cell_mem (evaluate w (env a) e) (Some v))
    by (eapply evaluate_sound; eauto;exact (proj1 Ha)).
  split.
  - eapply cells_set_sound; [exact(proj1 Ha)|exact Hav].
  - intros p q n k Hp Hq. unfold assign_memory; cbn [relational]. unfold get_pair.
    rewrite RF.mapi_o by (intros [p1 p2] [q1 q2] d [H1 H2];cbn in H1,H2;subst;reflexivity).
    destruct (RMap.find (p,q) (relational a)) as [d|] eqn:Hd; [|apply pair_top_sound].
    cbn [option_map]. eapply post_pair_sound; eauto.
    intros u t Hu Ht. pose proof (proj2 Ha p q u t Hu Ht) as Hr.
    unfold get_pair in Hr. rewrite Hd in Hr. exact Hr.
Qed.

Theorem assign_sound w a m x e v : 1<=w -> gamma a m -> eval w m e v ->
  gamma (assign w a x e) (update m x v).
Proof.
  intros Hw Ha He. destruct a as [a|]; [|contradiction].
  apply normalize_sound. eapply assign_memory_sound;eauto.
Qed.

Lemma state_fold_sound xs a m : In a xs -> gamma a m -> gamma (fold_right Memory.join None xs) m.
Proof.
  induction xs as [|b xs IH]; cbn [In fold_right]; [tauto|].
  intros [->|Hin] Ha; apply Memory.join_sound; [left;exact Ha|right;apply IH;assumption].
Qed.

Theorem store_sound w a m x y e v : 1<=w -> gamma a m -> m x=Some (Loc y) -> eval w m e v ->
  gamma (store w a x e) (update m y v).
Proof.
  intros Hw Ha Hx He. destruct a as [a|]; [|contradiction]. unfold store.
  eapply state_fold_sound; [apply in_map|eapply assign_sound;eauto].
  pose proof (proj1 Ha x) as H. rewrite Hx in H. exact H.
Qed.

Lemma target_sound w c e a m z : 1<=w -> gamma a m -> eval w m e (Int z) ->
  gamma (target w e (dispatch c z) a) m.
Proof.
  intros Hw Ha He. unfold dispatch.
  destruct (fetch (Normal z) c), (fetch (Ghost z) c); cbn [target]; try exact Ha;
    eapply filter_sound with (z:=1); try eassumption; try (cbn [truth];lia).
  all: replace 1 with (binary w Syntax.Eq z z) by (cbn [binary];rewrite Z.eqb_refl;reflexivity);
    apply EBinary; [exact He|constructor].
Qed.

Lemma jump_destinations_in c e q : In q (jump_destinations c e) -> In q (points c).
Proof.
  destruct e; cbn [jump_destinations]; try (intros H; exact H).
  intros [<-|[]]; apply dispatch_in.
Qed.

Lemma jump_destination_sound w c e m z : eval w m e (Int z) ->
  In (dispatch c z) (jump_destinations c e).
Proof.
  destruct e; cbn [jump_destinations]; try (intros _; apply dispatch_in).
  intro H; inversion H; subst; left; reflexivity.
Qed.

Lemma jump_target_sound w c e a m z : 1<=w -> gamma a m -> eval w m e (Int z) ->
  gamma (jump_target w e (dispatch c z) a) m.
Proof.
  intros Hw Ha He. destruct e; cbn [jump_target]; try exact Ha;
    eapply target_sound; eauto.
Qed.

Theorem local_simulation w c p a m q n : 1<=w -> gamma a m -> step w c (p,m) (q,n) ->
  exists b, In (q,b) (successors w c p a) /\ gamma b n.
Proof.
  intros Hw Ha Hstep. inversion Hstep; subst; unfold successors;
    match goal with Hfetch:fetch _ _=Some _ |- _ => rewrite Hfetch end.
  - eexists. split; [left;reflexivity|eapply assign_sound;eauto].
  - eexists. split; [left;reflexivity|eapply store_sound;eauto].
  - exists a. split; [left;reflexivity|exact Ha].
  - destruct b.
    + eexists. split; [left;reflexivity|eapply filter_sound;eauto].
    + eexists. split; [right;left;reflexivity|eapply filter_sound;eauto].
  - exists (jump_target w e (dispatch c z) a). split.
    + apply in_map_iff. exists (dispatch c z). split; [reflexivity|eapply jump_destination_sound;eauto].
    + eapply jump_target_sound;eauto.
Qed.
