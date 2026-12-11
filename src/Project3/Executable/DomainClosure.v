From DAnalyzer.Project3.Executable Require Export WideningLaws.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Definition cell_valid vars c := numeric_valid (numbers c) /\ incl (locations c) vars.

(* Lemmas and theorems. *)

Lemma canonical_set_valid modulus a : residue_valid modulus a -> residue_valid modulus (canonical_set a).
Proof. destruct a;cbn [residue_valid canonical_set];[tauto|intros H x Hx;apply H;now apply nodup_In in Hx]. Qed.

Lemma cap_residue_set_valid limit modulus a : residue_valid modulus a ->
  residue_valid modulus (cap_residue_set limit a).
Proof.
  destruct a;cbn [cap_residue_set residue_valid];[tauto|].
  destruct(Nat.leb _ _);cbn [residue_valid];tauto.
Qed.

Lemma rset_numeric_valid xs a : numeric_valid {|vr:=RSet xs;vs:=a|}.
Proof.
  split;intros x Hx;apply in_map_iff in Hx;destruct Hx as [z [<- Hz]];
    apply Z.mod_pos_bound;[exact modulus_left_positive|exact modulus_right_positive].
Qed.

Lemma constant_numeric_valid z : numeric_valid (constant z).
Proof.
  split;intros x Hx;destruct Hx as [<-|H];[apply Z.mod_pos_bound;exact modulus_left_positive|contradiction|
    apply Z.mod_pos_bound;exact modulus_right_positive|contradiction].
Qed.

Lemma top_numeric_valid w : numeric_valid (word_top w).
Proof. split;exact I. Qed.

Lemma canonical_numeric_valid a : numeric_valid a -> numeric_valid (canonical a).
Proof. intros [Hl Hr];split;apply canonical_set_valid;assumption. Qed.

Lemma rs_unary_valid modulus op a : 0<modulus -> residue_valid modulus (RS.runary modulus op a).
Proof.
  intro Hmod;destruct a;[exact I|]. intros x Hx;apply in_map_iff in Hx;
    destruct Hx as [z [<- Hz]];apply Z.mod_pos_bound,Hmod.
Qed.

Lemma rs_binary_valid modulus op a b : 0<modulus -> residue_valid modulus (RS.rbinary modulus op a b).
Proof.
  intros Hmod x Hx;apply in_flat_map in Hx;destruct Hx as [z [Hz Hx]].
  apply in_map_iff in Hx;destruct Hx as [y [<- Hy]];apply Z.mod_pos_bound,Hmod.
Qed.

Lemma rs_add_valid modulus a b : 0<modulus -> residue_valid modulus (RS.radd modulus a b).
Proof.
  intro Hmod;destruct a as [|xs],b as [|ys];cbn [RS.radd];try exact I.
  - destruct (RS.residue_elements modulus (RS.RSet ys));[intros x Hx;contradiction|exact I].
  - destruct (RS.residue_elements modulus (RS.RSet xs));[intros x Hx;contradiction|exact I].
  - apply rs_binary_valid,Hmod.
Qed.

Lemma rs_scale_all_valid modulus xs : 0<modulus -> residue_valid modulus (RS.rscale_all modulus xs).
Proof.
  intro Hmod. unfold RS.rscale_all. destruct (RS.residue_elements modulus (RS.RSet xs)) as [|k ks].
  - intros x Hx;contradiction.
  - destruct ks as [|j ks];[|apply rs_binary_valid,Hmod].
    destruct (Z.eqb k 0);[intros x [<-|H];[lia|contradiction]|].
    destruct (Z.eqb (Z.gcd k modulus) 1);[exact I|apply rs_binary_valid,Hmod].
Qed.

Lemma rs_mul_valid modulus a b : 0<modulus -> residue_valid modulus (RS.rmul modulus a b).
Proof.
  intro Hmod;destruct a,b;cbn [RS.rmul];[exact I|apply rs_scale_all_valid,Hmod|
    apply rs_scale_all_valid,Hmod|apply rs_binary_valid,Hmod].
Qed.

Lemma capped_valid op modulus a b : residue_valid modulus (op modulus a b) ->
  residue_valid modulus (capped_operation op modulus a b).
Proof. unfold capped_operation;destruct (Z.leb _ _);[tauto|intros _;exact I]. Qed.

Lemma add_numeric_valid a b : numeric_valid (Scalar.add a b).
Proof.
  apply canonical_numeric_valid;split;apply capped_valid;apply rs_add_valid;
    [exact modulus_left_positive|exact modulus_right_positive].
Qed.

Lemma neg_numeric_valid a : numeric_valid (Scalar.neg a).
Proof.
  apply canonical_numeric_valid;split;apply rs_unary_valid;[exact modulus_left_positive|exact modulus_right_positive].
Qed.

Lemma mul_numeric_valid a b : numeric_valid (Scalar.mul a b).
Proof.
  apply canonical_numeric_valid;split;apply capped_valid;apply rs_mul_valid;
    [exact modulus_left_positive|exact modulus_right_positive].
Qed.

Lemma wrapped_numeric_valid w a : numeric_valid a -> numeric_valid (wrapped w a).
Proof.
  intro H;unfold wrapped;destruct (exact_integers w);[exact H|].
  destruct (single a);[apply constant_numeric_valid|].
  destruct (ileb _ _);[exact H|split;exact I].
Qed.

Lemma bool_numeric_valid : numeric_valid bool_value.
Proof. apply rset_numeric_valid. Qed.

Lemma comparison_numeric_valid w op a b : numeric_valid (comparison w op a b).
Proof.
  unfold comparison;destruct (single a),(single b);auto using constant_numeric_valid,bool_numeric_valid.
Qed.

Lemma binary_numeric_valid w op a b : numeric_valid (binary_num w op a b).
Proof.
  destruct op;cbn [binary_num];auto using comparison_numeric_valid.
  - apply wrapped_numeric_valid,add_numeric_valid.
  - apply wrapped_numeric_valid,add_numeric_valid.
  - apply wrapped_numeric_valid,mul_numeric_valid.
Qed.

Lemma align_numeric_valid a : numeric_valid a -> numeric_valid (align_numeric a).
Proof.
  intro H;unfold align_numeric;destruct (fi(vs a)),(fc(vs a));try exact H.
  destruct (Z.ltb 0 step);exact H.
Qed.

Lemma reduce_numeric_valid a : numeric_valid a -> numeric_valid (reduce a).
Proof.
  intro H;unfold reduce;destruct (scalar_case (vs a));auto using bottom_numeric_valid,align_numeric_valid.
  destruct (memb a value);auto using bottom_numeric_valid,constant_numeric_valid.
Qed.

Lemma project_numeric_valid a : numeric_valid a -> numeric_valid (project_finite a).
Proof.
  intro H;unfold project_finite;destruct (fi(vs a)) as [|[l|] [u|]];try exact H.
  destruct (_ && _);[apply canonical_numeric_valid,rset_numeric_valid|exact H].
Qed.

Lemma restrict_numeric_valid a i : numeric_valid a -> numeric_valid (Scalar.restrict a i).
Proof. intro H;apply project_numeric_valid,reduce_numeric_valid,H. Qed.

Lemma input_numeric_valid w : numeric_valid (input_numeric w).
Proof. apply restrict_numeric_valid,top_numeric_valid. Qed.

Lemma rs_join_valid modulus a b : residue_valid modulus a -> residue_valid modulus b ->
  residue_valid modulus (RS.rjoin a b).
Proof.
  destruct a,b;cbn [RS.rjoin residue_valid];try tauto.
  intros Ha Hb x Hx;apply in_app_iff in Hx;destruct Hx;auto.
Qed.

Lemma join_numeric_valid a b : numeric_valid a -> numeric_valid b -> numeric_valid (Scalar.join a b).
Proof.
  intros [Hal Har] [Hbl Hbr];apply canonical_numeric_valid;split;apply rs_join_valid;assumption.
Qed.

Lemma widen_residue_set_valid limit modulus a b : residue_valid modulus a -> residue_valid modulus b ->
  residue_valid modulus (widen_residue_set limit a b).
Proof.
  intros Ha Hb;assert(Hj:residue_valid modulus(canonical_set(RS.rjoin a b)))
    by (apply canonical_set_valid,rs_join_valid;assumption).
  unfold widen_residue_set;destruct(RS.rleb b a);[exact Hj|].
  destruct limit;[apply cap_residue_set_valid|];exact Hj.
Qed.

Lemma widen_numeric_valid limit ts a b : numeric_valid a -> numeric_valid b -> numeric_valid (Scalar.widen_with limit ts a b).
Proof. intros [Hal Har] [Hbl Hbr];split;apply widen_residue_set_valid;assumption. Qed.

Lemma ijoin_valid a b : interval_valid (ijoin a b).
Proof.
  destruct (inormalize_inhabited a) as [Ha|[x Hx]].
  - unfold ijoin;rewrite Ha;cbn [ijoin_raw];apply inormalize_valid.
  - apply (@imem_interval_valid (ijoin a b) x),ijoin_sound;left;apply inormalize_spec,Hx.
Qed.

Lemma iadd_valid a b : interval_valid (iadd a b).
Proof.
  destruct (inormalize_inhabited a) as [Ha|[x Hx]],(inormalize_inhabited b) as [Hb|[y Hy]].
  - unfold iadd;rewrite Ha,Hb;exact I.
  - unfold iadd;rewrite Ha;destruct (inormalize b);exact I.
  - unfold iadd;rewrite Hb;destruct (inormalize a);exact I.
  - apply (@imem_interval_valid (iadd a b) (x+y)),iadd_sound;apply inormalize_spec;assumption.
Qed.

Lemma imul_valid a b : interval_valid (imul a b).
Proof.
  destruct (inormalize_inhabited a) as [Ha|[x Hx]],(inormalize_inhabited b) as [Hb|[y Hy]].
  - unfold imul;rewrite Ha,Hb;exact I.
  - unfold imul;rewrite Ha;destruct (inormalize b);exact I.
  - unfold imul;rewrite Hb;destruct (inormalize a);exact I.
  - apply (@imem_interval_valid (imul a b) (x*y)),imul_sound;apply inormalize_spec;assumption.
Qed.

Lemma imeet_valid a b : interval_valid (imeet a b).
Proof. destruct a,b;cbn [imeet];try exact I;apply inormalize_valid. Qed.

Lemma threshold_interval_valid ts a b : interval_valid a -> interval_valid b ->
  interval_valid (threshold_interval ts a b).
Proof.
  intros Ha Hb. destruct (inormalize_inhabited b) as [He|[x Hx]];rewrite (inormalize_id b Hb) in *.
  - subst b;destruct a;exact Ha.
  - apply (@imem_interval_valid (threshold_interval ts a b) x),threshold_interval_sound,Hx.
Qed.

Lemma scalar_widen_valid ts a b : interval_valid (fi a) -> interval_valid (fi(scalar_widen_with ts a b)).
Proof. intro H;rewrite scalar_widen_projection;cbn [fi];apply threshold_interval_valid;[exact H|apply ijoin_valid]. Qed.

Lemma pair_join_valid a b : pair_valid (pair_join a b).
Proof. split;apply ijoin_valid. Qed.

Lemma pair_widen_valid ts a b : pair_valid a -> pair_valid (pair_widen_with ts a b).
Proof. intros [Hs Hd];split;apply scalar_widen_valid;assumption. Qed.

Lemma undefined_cell_valid vars : cell_valid vars undefined.
Proof. split;[apply bottom_numeric_valid|intros x Hx;contradiction]. Qed.

Lemma memory_get_cell_valid vars a x : memory_valid vars a -> cell_valid vars (get (env a) x).
Proof.
  intro H;split;[eapply memory_get_numeric_valid;exact H|intros y Hy;exact(proj2(proj1 H) x y Hy)].
Qed.

Lemma cell_join_valid vars a b : cell_valid vars a -> cell_valid vars b -> cell_valid vars (cell_join a b).
Proof.
  intros [Ha Hla] [Hb Hlb];split;[apply join_numeric_valid;assumption|].
  intros y Hy. cbn [cell_join locations] in Hy;unfold union_locations in Hy.
  rewrite nodup_In,in_app_iff in Hy;destruct Hy;auto.
Qed.

Lemma cell_widen_valid limit ts vars a b : cell_valid vars a -> cell_valid vars b -> cell_valid vars (cell_widen_with limit ts a b).
Proof.
  intros [Ha Hla] [Hb Hlb];split;[apply widen_numeric_valid;assumption|].
  intros y Hy. cbn [cell_widen_with locations] in Hy;unfold union_locations in Hy.
  rewrite nodup_In,in_app_iff in Hy;destruct Hy;auto.
Qed.

Lemma get_join_cell a b x : get (cells_join a b) x=cell_join (get a x) (get b x).
Proof.
  unfold get,cells_join;rewrite SF.map2_1bis by reflexivity.
  destruct (SMap.find x a),(SMap.find x b);reflexivity.
Qed.

Lemma bounded_cells_widen limit ts vars a b : bounded_cells vars a -> bounded_cells vars b ->
  bounded_cells vars (cells_widen_with limit ts a b).
Proof.
  intros [Hka Hla] [Hkb Hlb];split.
  - intros x v Hx;unfold cells_widen_with in Hx;rewrite SF.map2_1bis in Hx by reflexivity.
    destruct (SMap.find x a) eqn:Ha,(SMap.find x b) eqn:Hb;
      try (eapply Hka;exact Ha);try (eapply Hkb;exact Hb);discriminate.
  - intros x y Hy;rewrite get_widen_cell in Hy;cbn [cell_widen_with locations] in Hy.
    unfold union_locations in Hy;rewrite nodup_In,in_app_iff in Hy;destruct Hy;
      [eapply Hla|eapply Hlb];eassumption.
Qed.

Lemma memory_join_valid vars a b : memory_valid vars a -> memory_valid vars b ->
  memory_valid vars (join_memory a b).
Proof.
  intros Ha Hb;split;[apply bounded_cells_join;[exact(proj1 Ha)|exact(proj1 Hb)]|];split.
  - intros x c Hx;cbn [join_memory env] in Hx.
    pose proof (@cell_join_valid vars (get (env a) x) (get (env b) x)
      (memory_get_cell_valid x Ha) (memory_get_cell_valid x Hb)) as Hc.
    rewrite <-get_join_cell in Hc;unfold get in Hc;rewrite Hx in Hc;exact(proj1 Hc).
  - intros x y d Hd;cbn [join_memory relational] in Hd;unfold pairs_join in Hd.
    rewrite RF.map2_1bis in Hd by reflexivity.
    destruct (RMap.find (x,y) (relational a)) as [da|] eqn:Hda,
      (RMap.find (x,y) (relational b)) as [db|] eqn:Hdb;try discriminate.
    inversion Hd;subst d. destruct (proj2(proj2 Ha) x y da Hda) as [Hx [Hy Hvalid]].
    repeat split;try assumption;apply ijoin_valid.
Qed.

Lemma memory_widen_valid limit ts vars a b : memory_valid vars a -> memory_valid vars b ->
  memory_valid vars (AM (cells_widen_with limit ts (env a) (env b)) (pairs_widen_with ts (relational a) (relational b))).
Proof.
  intros Ha Hb;split;[apply bounded_cells_widen;[exact(proj1 Ha)|exact(proj1 Hb)]|];split.
  - intros x c Hx;cbn [env] in Hx.
    pose proof (@cell_widen_valid limit ts vars (get (env a) x) (get (env b) x)
      (memory_get_cell_valid x Ha) (memory_get_cell_valid x Hb)) as Hc.
    rewrite <-get_widen_cell in Hc;unfold get in Hc;rewrite Hx in Hc;exact(proj1 Hc).
  - intros x y d Hd;cbn [relational] in Hd;unfold pairs_widen_with in Hd.
    rewrite RF.map2_1bis in Hd by reflexivity.
    destruct (RMap.find (x,y) (relational a)) as [da|] eqn:Hda,
      (RMap.find (x,y) (relational b)) as [db|] eqn:Hdb;try discriminate.
    inversion Hd;subst d. destruct (proj2(proj2 Ha) x y da Hda) as [Hx [Hy Hvalid]].
    split;[exact Hx|split;[exact Hy|apply pair_widen_valid,Hvalid]].
Qed.

Lemma state_join_valid vars a b : state_valid vars a -> state_valid vars b -> state_valid vars (Memory.join a b).
Proof. destruct a,b;cbn [state_valid Memory.join];auto using memory_join_valid. Qed.

Lemma state_widen_valid limit ts vars a b : state_valid vars a -> state_valid vars b -> state_valid vars (Memory.widen_with limit ts a b).
Proof. destruct a,b;cbn [state_valid Memory.widen_with];auto using memory_widen_valid. Qed.

Lemma normalize_valid vars a : memory_valid vars a -> state_valid vars (normalize a).
Proof. intro H;unfold normalize;destruct (s_forall _ _);[exact H|exact I]. Qed.

Lemma fold_cell_valid vars cs c : cell_valid vars c ->
  (forall d, In d cs -> cell_valid vars d) -> cell_valid vars (fold_right cell_join c cs).
Proof.
  intros Hc Hcs;induction cs as [|d ds IH];cbn [fold_right];[exact Hc|].
  apply cell_join_valid;[apply Hcs;left;reflexivity|apply IH;intros;apply Hcs;right;assumption].
Qed.

Lemma binary_alias_numeric_valid w op e f a b : numeric_valid (binary_alias w op e f a b).
Proof.
  unfold binary_alias;destruct (same_variable e f);[|apply binary_numeric_valid].
  destruct op;cbn;auto using constant_numeric_valid,binary_numeric_valid;
    apply wrapped_numeric_valid,mul_numeric_valid.
Qed.

Lemma evaluate_valid w vars a e : bounded_cells vars a ->
  (forall x, numeric_valid (numbers(get a x))) -> incl (variables_expr e) vars ->
  cell_valid vars (evaluate w a e).
Proof.
  intros Hbounded Hnumbers Hscope;split;[|intros y Hy;eapply evaluate_locations;eassumption].
  induction e;cbn [evaluate integer defined numbers address];
    auto using constant_numeric_valid,bottom_numeric_valid,input_numeric_valid,binary_alias_numeric_valid.
  - unfold dereference;cbn [defined numbers].
    assert (Hfold:cell_valid vars (fold_right cell_join impossible (map (get a) (locations(get a x))))).
    { apply fold_cell_valid.
      - split;[apply bottom_numeric_valid|intros y Hy;contradiction].
      - intros c Hc;apply in_map_iff in Hc;destruct Hc as [source [<- Hsource]].
        split;[apply Hnumbers|intros y Hy;exact(proj2 Hbounded source y Hy)]. }
    exact(proj1 Hfold).
  - apply wrapped_numeric_valid,neg_numeric_valid.
Qed.

Lemma refine_cell_valid vars a x c : memory_valid vars a -> In x vars -> cell_valid vars c ->
  memory_valid vars (refine_cell a x c).
Proof.
  intros Ha Hx [Hnum Hloc];split.
  - apply bounded_cells_add;[exact(proj1 Ha)|exact Hx|exact Hloc].
  - split.
    + intros y d Hy;cbn [refine_cell env] in Hy;rewrite SF.add_o in Hy.
      destruct (SMap.E.eq_dec x y);[inversion Hy;subst;exact Hnum|eapply(proj1(proj2 Ha));exact Hy].
    + exact(proj2(proj2 Ha)).
Qed.

Lemma restrict_var_valid vars a x i : memory_valid vars a -> In x vars -> memory_valid vars (restrict_var a x i).
Proof.
  intros Ha Hx;apply refine_cell_valid;try assumption;split;
    [apply restrict_numeric_valid;eapply memory_get_numeric_valid;exact Ha|intros y Hy;contradiction].
Qed.

Lemma numeric_pair_valid a x y : pair_valid (numeric_pair a x y).
Proof. split;apply iadd_valid. Qed.

Lemma mathematical_pair_valid vars a x y : memory_valid vars a -> pair_valid (mathematical_pair a x y).
Proof.
  intro Ha;unfold mathematical_pair;destruct (string_dec x y);[split;[apply imul_valid|cbn;lia]|].
  eapply memory_get_pair_valid;exact Ha.
Qed.

Lemma post_pair_valid vars a target e av offset form k old : memory_valid vars a -> pair_valid old ->
  pair_valid (post_pair a target e av offset form k old).
Proof.
  intros Ha Hold;destruct k as [x y];unfold post_pair.
  destruct (string_mem _ _);[|exact Hold].
  destruct e; try (destruct offset, form; try (split; apply imeet_valid); apply numeric_pair_valid).
  eapply mathematical_pair_valid;exact Ha.
Qed.

Lemma assign_valid w vars a x e : state_valid vars a -> In x vars -> incl (variables_expr e) vars ->
  state_valid vars (assign w a x e).
Proof.
  destruct a as [a|];[|tauto]. intros Ha Hx He. unfold assign;apply normalize_valid.
  assert (Hav:cell_valid vars (evaluate w (env a) e)).
  { apply evaluate_valid;[exact(proj1 Ha)|intro y;eapply memory_get_numeric_valid;exact Ha|exact He]. }
  split;[apply bounded_cells_add;[exact(proj1 Ha)|exact Hx|exact(proj2 Hav)]|];split.
  - intros y c Hy;cbn [assign_memory env] in Hy;rewrite SF.add_o in Hy.
    destruct (SMap.E.eq_dec x y);[inversion Hy;subst;exact(proj1 Hav)|eapply(proj1(proj2 Ha));exact Hy].
  - intros p q d Hd;cbn [assign_memory relational] in Hd.
    rewrite update_pairs_find in Hd.
    destruct (in_dec pair_key_eq_dec (p,q) (incident_pairs a x)).
    + destruct (RMap.find (p,q) (relational a)) as [old|] eqn:Hold;[|discriminate].
      inversion Hd;subst d. destruct (proj2(proj2 Ha) p q old Hold) as [Hp [Hq Hvalid]].
      split;[exact Hp|split;[exact Hq|]].
      exact (@post_pair_valid vars a x e (evaluate w (env a) e)
        (checked_offset w (env a) x e) (affine_assignment w (checked_offset w (env a) x e) e)
        (p,q) old Ha Hvalid).
    + exact (proj2(proj2 Ha) p q d Hd).
Qed.

Lemma store_valid w vars a x e : state_valid vars a -> incl (variables_expr e) vars ->
  state_valid vars (store w a x e).
Proof.
  destruct a as [a|];[|tauto]. intros Ha He;unfold store.
  assert (H:forall xs, incl xs vars -> state_valid vars
    (fold_right Memory.join None (map (fun y => assign w (Some a) y e) xs))).
  { induction xs as [|y ys IH];cbn [map fold_right];intro H;[exact I|].
    apply state_join_valid;[apply assign_valid;[exact Ha|apply H;left;reflexivity|exact He]|].
    apply IH;intros z Hz;apply H;right;exact Hz. }
  apply H;intros y Hy;exact(proj2(proj1 Ha) x y Hy).
Qed.

Lemma restrict_difference_valid vars a x y i : memory_valid vars a -> In x vars -> In y vars ->
  memory_valid vars (restrict_difference a x y i).
Proof.
  intros Ha Hx Hy;split;[exact(proj1 Ha)|split;[exact(proj1(proj2 Ha))|]].
  intros p q d Hd;cbn [restrict_difference relational] in Hd.
  assert (Hdec:{(x,y)=(p,q)}+{(x,y)<>(p,q)}) by (decide equality;apply string_dec).
  destruct Hdec as [Heq|Hne].
  - inversion Heq;subst p q. rewrite RF.add_eq_o in Hd by (split;reflexivity).
    inversion Hd;subst d.
    split;[exact Hx|split;[exact Hy|]];split;[exact(proj1(memory_get_pair_valid x y Ha))|apply imeet_valid].
  - rewrite RF.add_neq_o in Hd.
    + exact(proj2(proj2 Ha) p q d Hd).
    + intros [Hp Hq];apply Hne;cbn in Hp,Hq;subst;reflexivity.
Qed.

Lemma filter_pair_valid w vars op b a x y : memory_valid vars a -> In x vars -> In y vars ->
  memory_valid vars (filter_pair w op b a x y).
Proof.
  intros Ha Hx Hy;unfold filter_pair;apply restrict_var_valid;[apply restrict_var_valid|exact Hy];
    try assumption;apply restrict_difference_valid;assumption.
Qed.

Lemma reduce_pair_valid vars a x y : memory_valid vars a -> In x vars -> In y vars ->
  memory_valid vars (reduce_pair a x y).
Proof.
  intros Ha Hx Hy;unfold reduce_pair;destruct (_ && _);[|exact Ha].
  apply restrict_var_valid;[apply restrict_var_valid;assumption|exact Hy].
Qed.

Lemma reduce_relations_valid vars a : memory_valid vars a -> memory_valid vars (reduce_relations a).
Proof.
  intro Ha;unfold reduce_relations.
  assert (Hfold:forall (xs : list ((string*string)*pair_info)) m, memory_valid vars m ->
    (forall x y d, In ((x,y),d) xs -> In x vars /\ In y vars) ->
    memory_valid vars (fold_left (fun m binding => reduce_pair m (fst(fst binding)) (snd(fst binding))) xs m)).
  { induction xs as [|[[x y] d] xs IH];intros m Hm Hxs;[exact Hm|].
    cbn [fold_left fst snd]. apply IH.
    - destruct (Hxs x y d (or_introl eq_refl));apply reduce_pair_valid;assumption.
    - intros p q v Hv;apply (Hxs p q v);right;exact Hv. }
  apply Hfold;[exact Ha|]. intros x y d Hd;apply r_elements_find in Hd.
  destruct (proj2(proj2 Ha) x y d Hd) as [Hx [Hy Hvalid]];auto.
Qed.

Lemma filter_rule_valid w vars e b a : memory_valid vars a -> incl (variables_expr e) vars ->
  memory_valid vars (filter_rule w e b a).
Proof.
  intros Ha Hscope;destruct e;cbn [filter_rule];try exact Ha.
  - apply restrict_var_valid;[exact Ha|apply Hscope;left;reflexivity].
  - destruct e1,e2;cbn [filter_rule];try exact Ha.
    all: try (apply restrict_var_valid;[exact Ha|apply Hscope;cbn [variables_expr app In];auto]).
    apply filter_pair_valid;[exact Ha|apply Hscope;cbn [variables_expr app In];auto|apply Hscope;cbn [variables_expr app In];auto].
Qed.

Lemma basic_filter_valid w vars e b a : state_valid vars a -> incl (variables_expr e) vars ->
  state_valid vars (Filter.filter w e b a).
Proof.
  destruct a as [a|];[|tauto]. intros Ha Hscope;unfold Filter.filter.
  destruct (feasible _ _);[apply normalize_valid,reduce_relations_valid,filter_rule_valid;assumption|exact I].
Qed.

Lemma join_memories_valid vars default xs : memory_valid vars default ->
  (forall a, In a xs -> state_valid vars a) -> memory_valid vars (join_memories default xs).
Proof.
  intros Hdefault Hxs.
  assert (Hfold:state_valid vars (fold_right Memory.join None xs)).
  { induction xs as [|a xs IH];[exact I|];cbn [fold_right];apply state_join_valid;
      [apply Hxs;left;reflexivity|apply IH;intros;apply Hxs;right;assumption]. }
  unfold join_memories;destruct (fold_right Memory.join None xs);[exact Hfold|exact Hdefault].
Qed.

Lemma backward_deref_valid vars a p i : memory_valid vars a -> In p vars ->
  memory_valid vars (backward_deref a p i).
Proof.
  intros Ha Hp;unfold backward_deref;apply join_memories_valid;[exact Ha|].
  intros v Hv;apply in_map_iff in Hv;destruct Hv as [x [<- Hx]].
  apply normalize_valid,restrict_var_valid.
  - apply refine_cell_valid;[exact Ha|exact Hp|].
    split;[apply bottom_numeric_valid|intros y [<-|Hy];[exact(proj2(proj1 Ha) p x Hx)|contradiction]].
  - exact(proj2(proj1 Ha) p x Hx).
Qed.

Lemma incl_app_left {A} (xs ys zs : list A) : incl (xs++ys) zs -> incl xs zs.
Proof. intros H x Hx;apply H,in_app_iff;left;exact Hx. Qed.

Lemma incl_app_right {A} (xs ys zs : list A) : incl (xs++ys) zs -> incl ys zs.
Proof. intros H x Hx;apply H,in_app_iff;right;exact Hx. Qed.

Lemma backward_valid w vars e : forall a j, memory_valid vars a -> incl (variables_expr e) vars ->
  memory_valid vars (backward w e j a).
Proof.
  induction e;intros a j Ha Hscope;cbn [backward];try exact Ha.
  - apply restrict_var_valid;[exact Ha|apply Hscope;left;reflexivity].
  - apply backward_deref_valid;[exact Ha|apply Hscope;left;reflexivity].
  - destruct (safe_numeric _ _);[apply IHe;assumption|exact Ha].
  - apply IHe;assumption.
  - assert (Hleft:incl (variables_expr e1) vars) by (eapply incl_app_left;exact Hscope).
    assert (Hright:incl (variables_expr e2) vars) by (eapply incl_app_right;exact Hscope).
    destruct op;cbn [backward];try exact Ha.
    + destruct (safe_numeric _ _);[apply IHe2;[apply IHe1;assumption|exact Hright]|exact Ha].
    + destruct (safe_numeric _ _);[apply IHe2;[apply IHe1;assumption|exact Hright]|exact Ha].
    + destruct (safe_numeric _ _);[|exact Ha].
      destruct (single (numbers(evaluate w (env a) e1)));[apply IHe2;assumption|].
      destruct (single (numbers(evaluate w (env a) e2)));[apply IHe1;assumption|exact Ha].
Qed.

Lemma backward_guard_valid w vars e b a : memory_valid vars a -> incl (variables_expr e) vars ->
  memory_valid vars (backward_guard w e b a).
Proof.
  intros Ha Hscope;destruct e;cbn [backward_guard];try exact Ha.
  destruct (_ && _);[exact Ha|]. apply backward_valid;[apply backward_valid;[exact Ha|]|].
  - eapply incl_app_left;exact Hscope.
  - eapply incl_app_right;exact Hscope.
Qed.

Lemma filter_valid w vars e b a : state_valid vars a -> incl (variables_expr e) vars ->
  state_valid vars (Backward.filter w e b a).
Proof.
  destruct a as [a|];[|tauto]. intros Ha Hscope.
  pose proof (@basic_filter_valid w vars e b (Some a) Ha Hscope) as Hbasic.
  unfold Backward.filter;destruct (Filter.filter w e b (Some a)) as [basic|];[|exact I].
  apply normalize_valid;unfold contract;destruct (memory_leb _ _);[|exact Ha].
  apply reduce_relations_valid,backward_guard_valid;assumption.
Qed.

Lemma initial_valid vars : state_valid vars (initial vars).
Proof.
  split;[apply bounded_cells_empty|split].
  - intros x c Hc;rewrite SF.empty_o in Hc;discriminate.
  - assert (Hfold:forall ks, (forall x y, In (x,y) ks -> In x vars /\ In y vars) ->
      forall x y d, RMap.find (x,y)
        (fold_right (fun k r => RMap.add k pair_bottom r) (RMap.empty pair_info) ks)=Some d ->
        In x vars /\ In y vars /\ pair_valid d).
    { induction ks as [|[p q] ks IH];intros Hks x y d Hd;cbn [fold_right] in Hd.
      - rewrite RF.empty_o in Hd;discriminate.
      - destruct (string_dec x p) as [->|Hxp],(string_dec y q) as [->|Hyq].
        + rewrite RF.add_eq_o in Hd by (split;reflexivity). inversion Hd;subst d.
          destruct (Hks p q (or_introl eq_refl));repeat split;try assumption;exact I.
        + rewrite RF.add_neq_o in Hd by (intros [_ H];cbn in H;congruence).
          apply IH with (d:=d);[intros a b Hab;apply(Hks a b);right;exact Hab|exact Hd].
        + rewrite RF.add_neq_o in Hd by (intros [H _];cbn in H;congruence).
          apply IH with (d:=d);[intros a b Hab;apply(Hks a b);right;exact Hab|exact Hd].
        + rewrite RF.add_neq_o in Hd by (intros [H _];cbn in H;congruence).
          apply IH with (d:=d);[intros a b Hab;apply(Hks a b);right;exact Hab|exact Hd]. }
    apply Hfold. intros x y Hxy;apply in_flat_map in Hxy;destruct Hxy as [z [Hz Hxy]].
    apply in_map_iff in Hxy;destruct Hxy as [t [Heq Ht]];inversion Heq;subst;auto.
Qed.

Lemma fetch_binding_in p c i : fetch p c=Some i -> In (p,i) c.
Proof.
  rewrite fetch_spec. generalize (code_entries c).
  induction l as [|[q j] cs IH];cbn [fetch_entries];[discriminate|].
  destruct (point_eq_dec p q);intro H;[inversion H;subst;left;reflexivity|right;apply IH,H].
Qed.

Lemma compile_instruction_scope program : forall exit p i, In (p,i) (compile program exit) ->
  incl (instruction_variables i) (variables_cmd program).
Proof.
  change (forall exit p i, In (p,i) (compile_entries program exit) ->
    incl (instruction_variables i) (variables_cmd program)).
  induction program as [l x e|l x e|l a IHa b IHb|l e a IHa b IHb|l body IH g e|l e];
    intros exit p i Hin z Hz;cbn [compile_entries] in Hin.
  - destruct Hin as [Heq|H];[inversion Heq;subst;exact Hz|contradiction].
  - destruct Hin as [Heq|H];[inversion Heq;subst;exact Hz|contradiction].
  - destruct Hin as [Heq|Hin];[inversion Heq;subst;contradiction|].
    apply in_app_iff in Hin;cbn [variables_cmd];apply in_app_iff;destruct Hin as [Hin|Hin].
    + left;eapply IHa;eassumption.
    + right;eapply IHb;eassumption.
  - destruct Hin as [Heq|Hin];cbn [variables_cmd];apply in_app_iff.
    + inversion Heq;subst;left;exact Hz.
    + right;apply in_app_iff;apply in_app_iff in Hin;destruct Hin as [Hin|Hin].
      * left;eapply IHa;eassumption.
      * right;eapply IHb;eassumption.
  - destruct Hin as [Heq|[Heq|Hin]];cbn [variables_cmd];apply in_app_iff.
    + inversion Heq;subst;contradiction.
    + inversion Heq;subst;right;exact Hz.
    + left;eapply IH;eassumption.
  - destruct Hin as [Heq|H];[inversion Heq;subst;exact Hz|contradiction].
Qed.

Lemma compile_scoped program exit : code_scoped (compile program exit) (variables program).
Proof.
  intros p i Hi x Hx;unfold variables;apply nodup_In;eapply compile_instruction_scope;eassumption.
Qed.

Lemma filter_jump_literal_valid w vars e l a : state_valid vars a -> incl (variables_expr e) vars ->
  state_valid vars (filter_jump_literal w e l a).
Proof.
  intros Ha He. apply filter_valid; [exact Ha|].
  intros x Hx. cbn [variables_expr] in Hx. apply in_app_iff in Hx as [Hx|[]].
  exact (He x Hx).
Qed.

Lemma target_valid w vars e p a : state_valid vars a -> incl (variables_expr e) vars ->
  state_valid vars (target w e p a).
Proof. intros Ha He; destruct p; cbn [target]; auto using filter_jump_literal_valid. Qed.

Lemma jump_edge_state_valid w vars e edge a : state_valid vars a -> incl (variables_expr e) vars ->
  state_valid vars (jump_edge_state w e edge a).
Proof.
  intros Ha He. destruct edge as [q [l|]]; cbn [jump_edge_state].
  - apply filter_jump_literal_valid; assumption.
  - destruct e; cbn [jump_target]; auto using target_valid.
Qed.

Lemma successors_valid w c vars p a : code_scoped c vars -> state_valid vars a ->
  forall q b, In (q,b) (successors w c p a) -> state_valid vars b.
Proof.
  intros Hcode Ha q b Hin;unfold successors in Hin;destruct (fetch p c) as [i|] eqn:Hi;[|contradiction].
  pose proof (Hcode p i (@fetch_binding_in p c i Hi)) as Hscope.
  destruct i as [x e next|x e next|next|e yes no|e];cbn in Hin.
  - destruct Hin as [Heq|H];[inversion Heq;subst b;apply assign_valid;[exact Ha|apply Hscope;left;reflexivity|]|contradiction].
    intros y Hy;apply Hscope;right;exact Hy.
  - destruct Hin as [Heq|H];[inversion Heq;subst b;apply store_valid;[exact Ha|]|contradiction].
    intros y Hy;apply Hscope;right;exact Hy.
  - destruct Hin as [Heq|H];[inversion Heq;subst;exact Ha|contradiction].
  - destruct Hin as [Heq|[Heq|H]];try contradiction;inversion Heq;subst b;apply filter_valid;assumption.
  - apply in_map_iff in Hin as [edge [Heq _]]. inversion Heq; subst b.
    apply jump_edge_state_valid; assumption.
Qed.

Lemma rs_join_upper a b : RS.rleb a (canonical_set(RS.rjoin a b))=true /\
  RS.rleb b (canonical_set(RS.rjoin a b))=true.
Proof.
  destruct a,b;split;apply rs_leb_spec;cbn [RS.rjoin canonical_set];try exact I;
    intros x Hx;apply nodup_In,in_app_iff;auto.
Qed.

Lemma numeric_join_upper a b : Scalar.leb a (Scalar.join a b)=true /\ Scalar.leb b (Scalar.join a b)=true.
Proof.
  destruct (rs_join_upper (rleft(vr a)) (rleft(vr b))) as [Hl Gl].
  destruct (rs_join_upper (rright(vr a)) (rright(vr b))) as [Hr Gr].
  split;unfold Scalar.leb.
  - destruct (Scalar.emptyb a) eqn:Hempty;[reflexivity|].
    apply Bool.orb_true_iff;right;apply Bool.andb_true_iff;split.
    + unfold rleb;cbn [Scalar.join canonical vr rleft rright rjoin];rewrite Hl,Hr;reflexivity.
    + unfold sleb;apply Bool.andb_true_iff;split.
      * apply ileb_complete_valid;[apply numeric_nonempty_interval,Hempty|intros z Hz;apply ijoin_sound;left;exact Hz].
      * apply cleb_complete;intros z Hz;apply cjoin_sound;left;exact Hz.
  - destruct (Scalar.emptyb b) eqn:Hempty;[reflexivity|].
    apply Bool.orb_true_iff;right;apply Bool.andb_true_iff;split.
    + unfold rleb;cbn [Scalar.join canonical vr rleft rright rjoin];rewrite Gl,Gr;reflexivity.
    + unfold sleb;apply Bool.andb_true_iff;split.
      * apply ileb_complete_valid;[apply numeric_nonempty_interval,Hempty|intros z Hz;apply ijoin_sound;right;exact Hz].
      * apply cleb_complete;intros z Hz;apply cjoin_sound;right;exact Hz.
Qed.

Lemma cap_residue_set_upper limit a : RS.rleb a (cap_residue_set limit a)=true.
Proof. destruct a;[reflexivity|cbn [cap_residue_set];destruct(Nat.leb _ _);[apply rs_leb_refl|reflexivity]]. Qed.

Lemma rs_widen_upper limit a b :
  RS.rleb a (widen_residue_set limit a b)=true /\ RS.rleb b (widen_residue_set limit a b)=true.
Proof.
  destruct(rs_join_upper a b) as [Ha Hb];unfold widen_residue_set.
  destruct(RS.rleb b a);[auto|]. destruct limit;[|auto].
  split;eapply rs_leb_trans;
    [exact Ha|apply cap_residue_set_upper|exact Hb|apply cap_residue_set_upper].
Qed.

Lemma scalar_widen_upper_l ts a b : interval_valid (fi a) -> sleb a (scalar_widen_with ts a b)=true.
Proof.
  intro Ha;rewrite scalar_widen_projection;unfold sleb;cbn [fi fc];apply Bool.andb_true_iff;split.
  - apply ileb_complete_valid;[exact Ha|intros z Hz;apply threshold_interval_sound,ijoin_sound;left;exact Hz].
  - apply cleb_complete;intros z Hz;apply cjoin_sound;left;exact Hz.
Qed.

Lemma scalar_widen_upper_r ts a b : interval_valid (fi b) -> sleb b (scalar_widen_with ts a b)=true.
Proof.
  intro Hb;rewrite scalar_widen_projection;unfold sleb;cbn [fi fc];apply Bool.andb_true_iff;split.
  - apply ileb_complete_valid;[exact Hb|intros z Hz;apply threshold_interval_sound,ijoin_sound;right;exact Hz].
  - apply cleb_complete;intros z Hz;apply cjoin_sound;right;exact Hz.
Qed.

Lemma numeric_widen_upper limit ts a b : Scalar.leb a (Scalar.widen_with limit ts a b)=true /\
  Scalar.leb b (Scalar.widen_with limit ts a b)=true.
Proof.
  destruct (rs_widen_upper limit (rleft(vr a)) (rleft(vr b))) as [Hl Gl].
  destruct (rs_widen_upper limit (rright(vr a)) (rright(vr b))) as [Hr Gr].
  split;unfold Scalar.leb.
  - destruct (Scalar.emptyb a) eqn:Hempty;[reflexivity|].
    apply Bool.orb_true_iff;right;apply Bool.andb_true_iff;split.
    + unfold rleb;rewrite numeric_widen_left,numeric_widen_right,Hl,Hr;reflexivity.
    + rewrite numeric_widen_projection;apply scalar_widen_upper_l,numeric_nonempty_interval,Hempty.
  - destruct (Scalar.emptyb b) eqn:Hempty;[reflexivity|].
    apply Bool.orb_true_iff;right;apply Bool.andb_true_iff;split.
    + unfold rleb;rewrite numeric_widen_left,numeric_widen_right,Gl,Gr;reflexivity.
    + rewrite numeric_widen_projection;apply scalar_widen_upper_r,numeric_nonempty_interval,Hempty.
Qed.

Lemma cell_join_upper a b : cell_leb a (cell_join a b)=true /\ cell_leb b (cell_join a b)=true.
Proof.
  destruct (numeric_join_upper (numbers a) (numbers b)) as [Ha Hb].
  split;unfold cell_leb;cbn [cell_join may_undef numbers locations];
    repeat rewrite Bool.andb_true_iff;repeat split.
  - destruct (may_undef a),(may_undef b);reflexivity.
  - exact Ha.
  - apply forallb_forall;intros x Hx;apply string_mem_spec;unfold union_locations;
      apply nodup_In,in_app_iff;left;exact Hx.
  - destruct (may_undef a),(may_undef b);reflexivity.
  - exact Hb.
  - apply forallb_forall;intros x Hx;apply string_mem_spec;unfold union_locations;
      apply nodup_In,in_app_iff;right;exact Hx.
Qed.

Lemma cell_widen_upper limit ts a b : cell_leb a (cell_widen_with limit ts a b)=true /\
  cell_leb b (cell_widen_with limit ts a b)=true.
Proof.
  destruct (numeric_widen_upper limit ts (numbers a) (numbers b)) as [Ha Hb].
  split;unfold cell_leb;cbn [cell_widen_with may_undef numbers locations];
    repeat rewrite Bool.andb_true_iff;repeat split.
  - destruct (may_undef a),(may_undef b);reflexivity.
  - exact Ha.
  - apply forallb_forall;intros x Hx;apply string_mem_spec;unfold union_locations;
      apply nodup_In,in_app_iff;left;exact Hx.
  - destruct (may_undef a),(may_undef b);reflexivity.
  - exact Hb.
  - apply forallb_forall;intros x Hx;apply string_mem_spec;unfold union_locations;
      apply nodup_In,in_app_iff;right;exact Hx.
Qed.

Lemma pair_join_upper a b : pair_valid a -> pair_valid b ->
  pair_leb a (pair_join a b)=true /\ pair_leb b (pair_join a b)=true.
Proof.
  intros [Has Had] [Hbs Hbd].
  destruct (@sjoin_upper (sum_info a) (sum_info b) Has Hbs) as [Hs Gs].
  destruct (@sjoin_upper (diff_info a) (diff_info b) Had Hbd) as [Hd Gd].
  unfold pair_leb,pair_join;cbn [sum_info diff_info];rewrite Hs,Gs,Hd,Gd;auto.
Qed.

Lemma pair_widen_upper ts a b : pair_valid a -> pair_valid b ->
  pair_leb a (pair_widen_with ts a b)=true /\ pair_leb b (pair_widen_with ts a b)=true.
Proof.
  intros [Has Had] [Hbs Hbd]. unfold pair_leb,pair_widen_with;cbn [sum_info diff_info].
  rewrite (@scalar_widen_upper_l ts (sum_info a) (sum_info b) Has),
    (@scalar_widen_upper_l ts (diff_info a) (diff_info b) Had),
    (@scalar_widen_upper_r ts (sum_info a) (sum_info b) Hbs),
    (@scalar_widen_upper_r ts (diff_info a) (diff_info b) Hbd);auto.
Qed.

Lemma memory_join_upper vars a b : memory_valid vars a -> memory_valid vars b ->
  memory_leb a (join_memory a b)=true /\ memory_leb b (join_memory a b)=true.
Proof.
  intros Ha Hb;split;apply memory_leb_spec;split.
  - intro x;cbn [join_memory env];rewrite get_join_cell;apply (proj1(cell_join_upper _ _)).
  - intros x y;cbn [join_memory relational];unfold get_pair at 2,pairs_join.
    rewrite RF.map2_1bis by reflexivity.
    destruct (RMap.find (x,y) (relational a)) as [da|] eqn:Hda,
      (RMap.find (x,y) (relational b)) as [db|] eqn:Hdb;cbn [join_pair_options];try apply pair_leb_top.
    destruct (proj2(proj2 Ha) x y da Hda) as [_ [_ HvalidA]].
    destruct (proj2(proj2 Hb) x y db Hdb) as [_ [_ HvalidB]].
    unfold get_pair;rewrite Hda;exact(proj1(@pair_join_upper da db HvalidA HvalidB)).
  - intro x;cbn [join_memory env];rewrite get_join_cell;apply (proj2(cell_join_upper _ _)).
  - intros x y;cbn [join_memory relational];unfold get_pair at 2,pairs_join.
    rewrite RF.map2_1bis by reflexivity.
    destruct (RMap.find (x,y) (relational a)) as [da|] eqn:Hda,
      (RMap.find (x,y) (relational b)) as [db|] eqn:Hdb;cbn [join_pair_options];try apply pair_leb_top.
    destruct (proj2(proj2 Ha) x y da Hda) as [_ [_ HvalidA]].
    destruct (proj2(proj2 Hb) x y db Hdb) as [_ [_ HvalidB]].
    unfold get_pair;rewrite Hdb;exact(proj2(@pair_join_upper da db HvalidA HvalidB)).
Qed.

Lemma memory_widen_upper limit ts vars a b : memory_valid vars a -> memory_valid vars b ->
  memory_leb a (AM (cells_widen_with limit ts (env a) (env b)) (pairs_widen_with ts (relational a) (relational b)))=true /\
  memory_leb b (AM (cells_widen_with limit ts (env a) (env b)) (pairs_widen_with ts (relational a) (relational b)))=true.
Proof.
  intros Ha Hb;split;apply memory_leb_spec;split.
  - intro x;cbn [env];rewrite get_widen_cell;apply (proj1(cell_widen_upper _ _ _ _)).
  - intros x y;cbn [relational];rewrite get_widen_pair;apply (proj1(@pair_widen_upper ts _ _
      (memory_get_pair_valid x y Ha) (memory_get_pair_valid x y Hb))).
  - intro x;cbn [env];rewrite get_widen_cell;apply (proj2(cell_widen_upper _ _ _ _)).
  - intros x y;cbn [relational];rewrite get_widen_pair;apply (proj2(@pair_widen_upper ts _ _
      (memory_get_pair_valid x y Ha) (memory_get_pair_valid x y Hb))).
Qed.

Lemma state_join_upper vars a b : state_valid vars a -> state_valid vars b ->
  Memory.leb a (Memory.join a b)=true /\ Memory.leb b (Memory.join a b)=true.
Proof.
  destruct a,b;intros Ha Hb;cbn [Memory.leb Memory.join];try (split;try reflexivity;apply memory_leb_refl).
  apply memory_join_upper with (vars:=vars);assumption.
Qed.

Lemma state_widen_upper limit ts vars a b : state_valid vars a -> state_valid vars b ->
  Memory.leb a (Memory.widen_with limit ts a b)=true /\ Memory.leb b (Memory.widen_with limit ts a b)=true.
Proof.
  destruct a,b;intros Ha Hb;cbn [Memory.leb Memory.widen_with];try (split;try reflexivity;apply memory_leb_refl).
  apply memory_widen_upper with (vars:=vars);assumption.
Qed.
