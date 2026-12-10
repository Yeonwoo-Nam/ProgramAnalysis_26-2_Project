From DAnalyzer.Project3.Executable Require Export Solver.
From Stdlib Require Import SetoidList.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition interval_mod i := match i with
| IEmpty => false
| IRange (Some l) (Some u) => Z.leb (align_lower 260401 123 l) u
| _ => true end.

Definition possible_p1 a := negb (Scalar.emptyb a) && rmemb (vr a) 123 && interval_mod (fi(vs a)).

Definition sum_residue_possible modulus wanted a b :=
  match a,b with
  | RS.RAll,RS.RAll => true
  | RS.RSet xs,RS.RAll | RS.RAll,RS.RSet xs =>
      match xs with [] => false | _ => true end
  | RS.RSet xs,RS.RSet ys =>
      existsb (fun r => RS.rmemb modulus (RS.RSet ys) (wanted-r)) xs
  end.

Definition possible_p2 a x cx y cy :=
  let rx := vr (numbers cx) in let ry := vr (numbers cy) in
  smemb (sum_info (get_pair (relational a) x y)) 123 &&
  sum_residue_possible modulus_left 123 (rleft rx) (rleft ry) &&
  sum_residue_possible modulus_right 123 (rright rx) (rright ry).

Inductive candidate := P1At (p : point) (x : string) | P2At (p : point) (x y : string).

Definition memory_candidates p a :=
  flat_map (fun binding => let '(x,c):=binding in
    if possible_p1 (numbers c) then [P1At p x] else []) (SMap.elements (env a)) ++
  flat_map (fun binding => let '(x,cx):=binding in
    flat_map (fun binding => let '(y,cy):=binding in
      match String.compare x y with
      | Datatypes.Lt => if possible_p2 a x cx y cy then [P2At p x y] else []
      | _ => [] end) (SMap.elements (env a))) (SMap.elements (env a)).

Definition candidates i := flat_map (fun binding =>
  memory_candidates (key_point (fst binding)) (snd binding)) (PMap.elements i).

Definition memory_has_candidate a :=
  let cells := SMap.elements (env a) in
  if existsb (fun c => possible_p1 (numbers (snd c))) cells then true else
  existsb (fun '(x,cx) => existsb (fun '(y,cy) =>
    match String.compare x y with
    | Datatypes.Lt => possible_p2 a x cx y cy
    | _ => false
    end) cells) cells.

Definition has_candidate i :=
  existsb (fun binding => memory_has_candidate (snd binding)) (PMap.elements i).

(* Lemmas and theorems. *)

Local Definition nonempty {A} (xs : list A) := match xs with [] => false | _ => true end.

Local Lemma nonempty_app A (xs ys : list A) :
  nonempty (xs ++ ys) = (if nonempty xs then true else nonempty ys).
Proof. destruct xs; reflexivity. Qed.

Local Lemma nonempty_flat_map A B (f : A -> list B) xs :
  nonempty (flat_map f xs) = existsb (fun x => nonempty (f x)) xs.
Proof.
  induction xs as [|x xs IH]; cbn [flat_map existsb]; [reflexivity|].
  rewrite nonempty_app, IH. destruct (nonempty (f x)); reflexivity.
Qed.

Local Lemma existsb_pointwise A (f g : A -> bool) xs :
  (forall x, f x = g x) -> existsb f xs = existsb g xs.
Proof. intro H; induction xs; cbn; [reflexivity|now rewrite H, IHxs]. Qed.

Local Lemma memory_has_candidate_spec p a :
  nonempty (memory_candidates p a) = memory_has_candidate a.
Proof.
  unfold memory_candidates, memory_has_candidate.
  rewrite nonempty_app, !nonempty_flat_map.
  replace (existsb _ (SMap.elements (env a)))
    with (existsb (fun c => possible_p1 (numbers (snd c))) (SMap.elements (env a))).
  - destruct (existsb _ _); [reflexivity|].
    apply existsb_pointwise. intros [x cx]; cbn [nonempty].
    rewrite nonempty_flat_map.
    apply existsb_pointwise. intros [y cy].
    cbn. destruct (String.compare x y); [reflexivity| |reflexivity].
    destruct (possible_p2 a x cx y cy); reflexivity.
  - apply existsb_pointwise. intros [x c]; cbn.
    destruct (possible_p1 (numbers c)); reflexivity.
Qed.

Lemma has_candidate_false i : has_candidate i = false <-> candidates i = [].
Proof.
  assert (H : nonempty (candidates i) = has_candidate i).
  { unfold candidates, has_candidate. rewrite nonempty_flat_map.
    apply existsb_pointwise. intro binding. apply memory_has_candidate_spec. }
  rewrite <- H. destruct (candidates i); cbn [nonempty]; split; congruence.
Qed.

Lemma interval_mod_sound i z : imem i z -> z mod 260401=123 -> interval_mod i=true.
Proof.
  intros Hi Hz. destruct i as [|[l|] [u|]]; cbn [imem interval_mod] in *; try contradiction; try reflexivity.
  apply Z.leb_le. assert (Hc:cmem (Cong 260401 123) z).
  { exists (z/260401). pose proof (Z.div_mod z 260401 ltac:(lia)). lia. }
  pose proof (@align_lower_le 260401 123 l z ltac:(lia) (proj1 Hi) Hc). lia.
Qed.

Lemma possible_p1_sound a z : contains a z -> z mod 260401=123 -> possible_p1 a=true.
Proof.
  intros H Hz. unfold possible_p1. apply Bool.andb_true_iff;split.
  - apply Bool.andb_true_iff;split.
    + destruct (Scalar.emptyb a) eqn:He; [exfalso;eapply Scalar.emptyb_sound;eauto|reflexivity].
    + apply rmemb_spec. eapply rmem_same_mod; [|exact(proj1 H)].
      change (z mod 260401=123 mod 260401). rewrite Hz. reflexivity.
  - eapply interval_mod_sound; [exact(proj1(proj2 H))|exact Hz].
Qed.

Lemma possible_p2_sound a m x y u v cx cy : represents a m ->
  m x=Some (Int u) -> m y=Some (Int v) -> contains (numbers cx) u -> contains (numbers cy) v ->
  u+v=123 -> possible_p2 a x cx y cy=true.
Proof.
  assert (Hres:forall modulus a b u v, 0<modulus ->
    RS.rmem modulus a u -> RS.rmem modulus b v -> sum_residue_possible modulus (u+v) a b=true).
  { intros modulus [|xs] [|ys] j k Hmod Hj Hk; cbn [sum_residue_possible RS.rmem] in *.
    - reflexivity.
    - now destruct ys.
    - now destruct xs.
    - apply existsb_exists. exists (j mod modulus). split; [exact Hj|].
      apply RS.rmemb_spec. cbn [RS.rmem].
      replace (j+k-j mod modulus) with (k+(j/modulus)*modulus)
        by (pose proof (Z.div_mod j modulus ltac:(lia)); lia).
      rewrite Z.mod_add by lia. exact Hk. }
  intros Ha Hx Hy [[Hul Hur] _] [[Hvl Hvr] _] Hsum.
  unfold possible_p2. rewrite !Bool.andb_true_iff. split; [split|].
  - apply smemb_spec. rewrite <-Hsum. exact (proj1 (proj2 Ha x y u v Hx Hy)).
  - rewrite <-Hsum. apply Hres; [apply modulus_left_positive|exact Hul|exact Hvl].
  - rewrite <-Hsum. apply Hres; [apply modulus_right_positive|exact Hur|exact Hvr].
Qed.

Lemma s_find_elements {A} (m : SMap.t A) x v : SMap.find x m=Some v -> In (x,v) (SMap.elements m).
Proof.
  intro H. apply SMap.find_2,SMap.elements_1 in H.
  apply InA_alt in H. destruct H as [[k u] [He Hin]].
  change (x=k /\ v=u) in He. destruct He;subst;exact Hin.
Qed.

Lemma integer_binding a m x z : represents a m -> m x=Some (Int z) ->
  exists c, In (x,c) (SMap.elements (env a)) /\ contains (numbers c) z.
Proof.
  intros Ha Hx. pose proof (proj1 Ha x) as Hn. rewrite Hx in Hn. unfold get in Hn.
  destruct (SMap.find x (env a)) as [c|] eqn:Hc.
  - exists c;split;[apply s_find_elements,Hc|exact Hn].
  - exfalso. exact (Scalar.bottom_empty Hn).
Qed.
Arguments integer_binding {a m x z} _ _.

Lemma memory_p1_at p a m x z : represents a m -> m x=Some (Int z) ->
  z mod 260401=123 -> In (P1At p x) (memory_candidates p a).
Proof.
  intros Ha Hx Hz. destruct (integer_binding Ha Hx) as [cx [Hcx Hn]].
  unfold memory_candidates. apply in_or_app;left.
  apply in_flat_map. exists (x,cx);split;[exact Hcx|]. cbn.
  rewrite (possible_p1_sound Hn Hz). left;reflexivity.
Qed.

Lemma memory_p1_candidate p a m : represents a m -> P1 m ->
  exists mark, In mark (memory_candidates p a).
Proof.
  intros Ha [x [z [Hx Hz]]]. exists (P1At p x). eapply memory_p1_at; eassumption.
Qed.

Lemma memory_p2_oriented p a m x y u v : represents a m ->
  m x=Some (Int u) -> m y=Some (Int v) -> u+v=123 -> String.compare x y=Datatypes.Lt ->
  In (P2At p x y) (memory_candidates p a).
Proof.
  intros Ha Hx Hy Hsum Horder.
  destruct (integer_binding Ha Hx) as [cx [Hcx Hu]].
  destruct (integer_binding Ha Hy) as [cy [Hcy Hv]].
  unfold memory_candidates. apply in_or_app;right.
  apply in_flat_map. exists (x,cx);split;[exact Hcx|]. cbn.
  apply in_flat_map. exists (y,cy);split;[exact Hcy|]. cbn. rewrite Horder.
  rewrite (@possible_p2_sound a m x y u v cx cy Ha Hx Hy Hu Hv Hsum). left;reflexivity.
Qed.

Lemma memory_p2_candidate p a m : represents a m -> P2 m ->
  exists mark, In mark (memory_candidates p a).
Proof.
  intros Ha [x [y [u [v [Hne [Hx [Hy Hsum]]]]]]].
  destruct (String.compare x y) eqn:Horder.
  - apply String.compare_eq_iff in Horder;contradiction.
  - exists (P2At p x y). eapply memory_p2_oriented;eauto.
  - exists (P2At p y x). eapply memory_p2_oriented; try eassumption; [lia|].
    rewrite String.compare_antisym,Horder. reflexivity.
Qed.

Lemma candidates_cover i p m : gamma (lookup_state i p) m ->
  (P1 m \/ P2 m) -> exists mark, In mark (candidates i).
Proof.
  intros Ha Hp. unfold lookup_state in Ha.
  destruct (PMap.find (point_key p) i) as [a|] eqn:Hfind; [|contradiction].
  assert (Hmark:exists mark,In mark (memory_candidates p a)).
  { destruct Hp; [eapply memory_p1_candidate|eapply memory_p2_candidate];eauto. }
  destruct Hmark as [mark Hmark]. exists mark. unfold candidates. apply in_flat_map.
  exists (point_key p,a). split; [apply p_elements_find,Hfind|].
  cbn. rewrite point_key_roundtrip. exact Hmark.
Qed.

Lemma candidate_at_point i p a mark :
  lookup_state i p=Some a -> In mark (memory_candidates p a) -> In mark (candidates i).
Proof.
  intros Ha Hmark. unfold lookup_state in Ha. unfold candidates.
  apply in_flat_map. exists (point_key p,a). split.
  - apply p_elements_find,Ha.
  - cbn. now rewrite point_key_roundtrip.
Qed.

Theorem candidates_absent i : candidates i=[] ->
  forall p m, gamma (lookup_state i p) m -> ~P1 m /\ ~P2 m.
Proof.
  intros Hempty p m Ha. split; intro Hp;
    assert (Hsome:exists mark,In mark (candidates i)) by (eapply candidates_cover;eauto);
    destruct Hsome as [mark Hin];rewrite Hempty in Hin;contradiction.
Qed.
