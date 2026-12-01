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

Definition post_pair (w : Z) a target e av (k : string*string) old :=
  let '(x,y):=k in
  if string_mem target [x;y] then
    match e with
    | Var source => mathematical_pair a (renamed target source x) (renamed target source y)
    | _ => numeric_pair (SMap.add target av (env a)) x y
    end
  else old.

Definition assign_memory w a x e :=
  let av:=evaluate w (env a) e in
  AM (SMap.add x av (env a)) (RMap.mapi (post_pair w a x e av) (relational a)).

Definition assign w (a : state) x e := match a with
| None => None | Some a => normalize (assign_memory w a x e) end.

Definition store w a x e := match a with None => None | Some m =>
  fold_right Memory.join None (map (fun y => assign w a y e) (locations (get (env m) x))) end.

Definition target w e p a := match p with
| End => a | Normal l | Ghost l => Backward.filter w (Binary Syntax.Eq e (Lit l)) true a end.

Definition successors w c p a : list (point*state) := match fetch p c with
| None => []
| Some (ISet x e q) => [(q,assign w a x e)]
| Some (IWrite x e q) => [(q,store w a x e)]
| Some (INop q) => [(q,a)]
| Some (ITest e yes no) => [(yes,Backward.filter w e true a);(no,Backward.filter w e false a)]
| Some (IJump e) => map (fun q => (q,target w e q a)) (points c)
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

Lemma post_pair_sound w a m target e av v x y old :
  represents a m -> eval w m e v -> cell_mem av (Some v) ->
  (forall u t, m x=Some (Int u) -> m y=Some (Int t) -> pair_mem old u t) ->
  forall u t, update m target v x=Some (Int u) -> update m target v y=Some (Int t) ->
  pair_mem (post_pair w a target e av (x,y) old) u t.
Proof.
  intros Ha He Hav Hold u t Hx Hy. unfold post_pair.
  destruct (string_mem target [x;y]) eqn:Htarget.
  - destruct e; try (eapply numeric_pair_sound; [eapply cells_set_sound;[exact(proj1 Ha)|exact Hav]|exact Hx|exact Hy]).
    inversion He; subst. rewrite (@copied_lookup m target x0 v x H0) in Hx.
    rewrite (@copied_lookup m target x0 v y H0) in Hy.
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
  - exists (target w e (dispatch c z) a). split.
    + apply in_map_iff. exists (dispatch c z). split; [reflexivity|apply dispatch_in].
    + eapply target_sound;eauto.
Qed.
