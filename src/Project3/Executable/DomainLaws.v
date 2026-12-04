From DAnalyzer.Project3.Executable Require Export Stabilization.
From Stdlib Require Import SetoidList.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

(* Finite support and structural order laws for the executable domain. *)
Definition bounded_cells vars (a : cells) :=
  (forall x c, SMap.find x a=Some c -> In x vars) /\
  (forall x y, In y (locations (get a x)) -> In y vars).

Definition bounded_state vars (a : state) := match a with
| None => True | Some a => bounded_cells vars (env a) end.

Definition instruction_variables i := match i with
| ISet x e _ | IWrite x e _ => x::variables_expr e
| ITest e _ _ | IJump e => variables_expr e | INop _ => [] end.

Definition code_scoped (c : code) vars := forall p i, In (p,i) c ->
  incl (instruction_variables i) vars.

(* Lemmas and theorems. *)

Lemma scalar_leb_top a : Scalar.leb a vtop=true.
Proof.
  unfold Scalar.leb,rleb,sleb,ileb,cleb,vtop,stop,itop,ctop.
  cbn [vr vs fi fc rleft rright RAll RS.rleb].
  destruct (rleft(vr a)),(rright(vr a));cbn [RS.rleb];
    destruct (fi(vs a)) as [|[l|] [u|]];cbn [lower_le upper_le];
    destruct (fc(vs a));cbn [dividesb];cbn;rewrite ?Z.mod_1_r;cbn;apply Bool.orb_true_r.
Qed.

Lemma cell_leb_top vars c :
  (forall y, In y (locations c) -> In y vars) -> cell_leb c (top_cell vars)=true.
Proof.
  intro H. unfold cell_leb,top_cell. cbn [may_undef numbers locations].
  rewrite scalar_leb_top. destruct (may_undef c);cbn [implb Bool.andb_true_l].
  all: apply forallb_forall;intros y Hy;apply string_mem_spec,H,Hy.
Qed.

Lemma bounded_cells_empty vars : bounded_cells vars (SMap.empty cell).
Proof.
  split;intros.
  - rewrite SF.empty_o in H;discriminate.
  - unfold get in H;rewrite SF.empty_o in H;exact (False_rect _ H).
Qed.

Lemma top_cells_bounded vars :
  bounded_cells vars (fold_right (fun x m => SMap.add x (top_cell vars) m) (SMap.empty cell) vars).
Proof.
  assert (H:forall xs, incl xs vars -> bounded_cells vars
    (fold_right (fun x m => SMap.add x (top_cell vars) m) (SMap.empty cell) xs)).
  { induction xs as [|x xs IH];intro Hin;[apply bounded_cells_empty|].
    assert (Htail:incl xs vars) by (intros y Hy;apply Hin;right;assumption).
    destruct (IH Htail) as [Hkeys Hloc]. split.
    - intros y v Hy. cbn [fold_right] in Hy. rewrite SF.add_o in Hy.
      destruct (SMap.E.eq_dec x y);[subst;apply Hin;left;reflexivity|eapply Hkeys;exact Hy].
    - intros y z Hz. cbn [fold_right] in Hz. unfold get in Hz;rewrite SF.add_o in Hz.
      destruct (SMap.E.eq_dec x y);[exact Hz|eapply Hloc;exact Hz]. }
  apply H. intros x Hx;exact Hx.
Qed.

Lemma top_state_bounded vars : bounded_state vars (top_memory vars).
Proof. apply top_cells_bounded. Qed.

Lemma bounded_cells_leb_top vars a : bounded_cells vars a ->
  cells_leb a
    (fold_right (fun x m => SMap.add x (top_cell vars) m) (SMap.empty cell) vars)=true.
Proof.
  intros [Hkeys Hloc]. cbn [env].
  assert (Hpoint:forall x, cell_leb (get a x)
    (get (fold_right (fun x m => SMap.add x (top_cell vars) m) (SMap.empty cell) vars) x)=true).
  { intro x. destruct (in_dec string_dec x vars) as [Hin|Hout].
    - rewrite top_cell_lookup by assumption. apply cell_leb_top. intros y Hy;eapply Hloc;exact Hy.
    - assert (Ha:SMap.find x a=None).
      { destruct (SMap.find x a) eqn:Ha;[exfalso;apply Hout;eapply Hkeys;exact Ha|reflexivity]. }
      destruct (top_cells_bounded vars) as [Ht _].
      assert (Hb:SMap.find x (fold_right (fun x m => SMap.add x (top_cell vars) m) (SMap.empty cell) vars)=None).
      { destruct (SMap.find x (fold_right (fun x m => SMap.add x (top_cell vars) m) (SMap.empty cell) vars)) eqn:Hb;[exfalso;apply Hout;eapply Ht;exact Hb|reflexivity]. }
      unfold get;rewrite Ha,Hb. reflexivity. }
  unfold cells_leb,s_forall. apply Bool.andb_true_iff;split;
    apply forallb_forall;intros [x v] Hbinding;cbn.
  - specialize (Hpoint x). unfold get at 1 in Hpoint.
    rewrite (s_elements_find Hbinding) in Hpoint. exact Hpoint.
  - specialize (Hpoint x). unfold get at 2 in Hpoint.
    rewrite (s_elements_find Hbinding) in Hpoint. exact Hpoint.
Qed.

Lemma bounded_state_leb_top vars a : bounded_state vars a -> Memory.leb a (top_memory vars)=true.
Proof.
  destruct a as [a|];[|reflexivity]. intro H. unfold top_memory,Memory.leb,memory_leb.
  cbn [env relational]. rewrite bounded_cells_leb_top by exact H.
  reflexivity.
Qed.

Lemma normalize_bounded vars a : bounded_cells vars (env a) -> bounded_state vars (normalize a).
Proof. unfold normalize. destruct (s_forall _ _);cbn [bounded_state];tauto. Qed.

Lemma bounded_cells_add vars a x c : bounded_cells vars a -> In x vars ->
  (forall y, In y (locations c) -> In y vars) -> bounded_cells vars (SMap.add x c a).
Proof.
  intros [Hkeys Hloc] Hx Hc. split.
  - intros y v Hy. rewrite SF.add_o in Hy. destruct (SMap.E.eq_dec x y);[subst;assumption|eapply Hkeys;exact Hy].
  - intros y z Hz. unfold get in Hz;rewrite SF.add_o in Hz.
    destruct (SMap.E.eq_dec x y);[apply Hc,Hz|eapply Hloc;exact Hz].
Qed.

Lemma joined_locations a b x : locations (get (cells_join a b) x)=
  union_locations (locations (get a x)) (locations (get b x)).
Proof.
  unfold get,cells_join. rewrite SF.map2_1bis by reflexivity.
  destruct (SMap.find x a), (SMap.find x b);reflexivity.
Qed.

Lemma bounded_cells_join vars a b : bounded_cells vars a -> bounded_cells vars b ->
  bounded_cells vars (cells_join a b).
Proof.
  intros [Hka Hla] [Hkb Hlb]. split.
  - intros x v Hx. unfold cells_join in Hx. rewrite SF.map2_1bis in Hx by reflexivity.
    destruct (SMap.find x a) eqn:Ha, (SMap.find x b) eqn:Hb;
      try (eapply Hka;exact Ha);try (eapply Hkb;exact Hb);discriminate.
  - intros x y Hy. rewrite joined_locations in Hy. unfold union_locations in Hy.
    rewrite nodup_In,in_app_iff in Hy. destruct Hy as [Hy|Hy];[eapply Hla|eapply Hlb];exact Hy.
Qed.

Lemma bounded_state_join vars a b : bounded_state vars a -> bounded_state vars b ->
  bounded_state vars (Memory.join a b).
Proof.
  destruct a as [a|],b as [b|];cbn [bounded_state Memory.join join_memory env];
    auto using bounded_cells_join.
Qed.

Lemma joined_cell_locations vars a b :
  (forall y, In y (locations a) -> In y vars) ->
  (forall y, In y (locations b) -> In y vars) ->
  forall y, In y (locations (cell_join a b)) -> In y vars.
Proof.
  intros Ha Hb y Hy. cbn [cell_join locations] in Hy. unfold union_locations in Hy.
  rewrite nodup_In,in_app_iff in Hy. destruct Hy;auto.
Qed.

Lemma evaluate_locations w vars a e : bounded_cells vars a -> incl (variables_expr e) vars ->
  forall y, In y (locations (evaluate w a e)) -> In y vars.
Proof.
  intros [Hkeys Hloc] He. induction e;intros y Hy;cbn [evaluate locations integer] in Hy;try contradiction.
  - eapply Hloc;exact Hy.
  - apply He. exact Hy.
  - unfold dereference in Hy;cbn [defined locations] in Hy.
    assert (Hfold:forall cs, (forall c, In c cs -> forall z, In z (locations c) -> In z vars) ->
      forall z, In z (locations (fold_right cell_join impossible cs)) -> In z vars).
    { induction cs as [|c cs IH];cbn [fold_right locations impossible In];[tauto|].
      intro H. apply joined_cell_locations.
      - intros z Hz. exact (H c (or_introl eq_refl) z Hz).
      - apply IH. intros d Hd z Hz. exact (H d (or_intror Hd) z Hz). }
    eapply Hfold;[|exact Hy]. intros c Hc z Hz. apply in_map_iff in Hc.
    destruct Hc as [source [<- Hsource]]. eapply Hloc;exact Hz.
Qed.

Lemma assign_bounded w vars a x e : bounded_state vars a -> In x vars ->
  incl (variables_expr e) vars -> bounded_state vars (assign w a x e).
Proof.
  destruct a as [a|];[|tauto]. intros Ha Hx He. unfold assign.
  apply normalize_bounded. cbn [assign_memory env]. apply bounded_cells_add;try assumption.
  apply evaluate_locations;assumption.
Qed.

Lemma store_bounded w vars a x e : bounded_state vars a ->
  incl (variables_expr e) vars -> bounded_state vars (store w a x e).
Proof.
  destruct a as [a|];[|tauto]. intros Ha He. unfold store.
  assert (H:forall xs, (forall y, In y xs -> In y vars) ->
    bounded_state vars (fold_right Memory.join None (map (fun y => assign w (Some a) y e) xs))).
  { induction xs as [|y ys IH];cbn [map fold_right bounded_state];[tauto|]. intro H.
    apply bounded_state_join;[apply assign_bounded;[exact Ha|apply H;left;reflexivity|exact He]|].
    apply IH;intros z Hz;apply H;right;assumption. }
  apply H. intros y Hy. exact (proj2 Ha x y Hy).
Qed.

Lemma filter_leb_self w a e b : Memory.leb a a=true ->
  Memory.leb (Backward.filter w e b a) a=true.
Proof.
  destruct a as [a|];[|reflexivity]. intro Hrefl. unfold Backward.filter.
  destruct (Filter.filter w e b (Some a)) as [basic|];[|reflexivity].
  unfold contract. destruct (memory_leb _ _) eqn:Hle;
    unfold normalize;destruct (s_forall _ _);try reflexivity;assumption.
Qed.

Lemma lower_le_trans a b c : lower_le a b=true -> lower_le b c=true -> lower_le a c=true.
Proof.
  destruct a as [a|],b as [b|],c as [c|];cbn [lower_le];try discriminate;try reflexivity.
  rewrite !Z.leb_le. lia.
Qed.

Lemma upper_le_trans a b c : upper_le a b=true -> upper_le b c=true -> upper_le a c=true.
Proof.
  destruct a as [a|],b as [b|],c as [c|];cbn [upper_le];try discriminate;try reflexivity.
  rewrite !Z.leb_le. lia.
Qed.

Lemma ileb_refl i : ileb i i=true.
Proof. destruct i as [|[l|] [u|]];cbn [ileb lower_le upper_le];rewrite ?Z.leb_refl;reflexivity. Qed.

Lemma ileb_trans i j k : ileb i j=true -> ileb j k=true -> ileb i k=true.
Proof.
  destruct i as [|l u],j as [|p q],k as [|r s];cbn [ileb];try discriminate;try reflexivity.
  rewrite !Bool.andb_true_iff. intros [Hl Hu] [Gl Gu];split;
    [eapply lower_le_trans|eapply upper_le_trans];eassumption.
Qed.

Lemma cleb_complete a b : congruence_le a b -> cleb a b=true.
Proof.
  destruct a as [|d r],b as [|e s];cbn [cleb];try reflexivity.
  - intro H. exfalso. apply (H r). exists 0;ring.
  - intro H. assert (Hr:cmem (Cong e s) r) by (apply H;exists 0;ring).
    assert (Hd:cmem (Cong e s) (d+r)) by (apply H;exists 1;ring).
    apply Bool.andb_true_iff;split;apply dividesb_spec;
      destruct Hr as [x Hx],Hd as [y Hy];[exists (y-x)|exists x];nia.
Qed.

Lemma cleb_refl a : cleb a a=true.
Proof. apply cleb_complete;intros z Hz;exact Hz. Qed.

Lemma cleb_trans a b c : cleb a b=true -> cleb b c=true -> cleb a c=true.
Proof. intros H G. apply cleb_complete. intros z Hz. eapply cleb_sound;[exact G|]. eapply cleb_sound;eassumption. Qed.

Lemma sleb_refl a : sleb a a=true.
Proof. unfold sleb;rewrite ileb_refl,cleb_refl;reflexivity. Qed.

Lemma sleb_trans a b c : sleb a b=true -> sleb b c=true -> sleb a c=true.
Proof.
  unfold sleb;rewrite !Bool.andb_true_iff. intros [Hi Hc] [Gi Gc];split;
    [eapply ileb_trans|eapply cleb_trans];eassumption.
Qed.

Lemma rs_leb_spec a b : RS.rleb a b=true <-> match a,b with
| RS.RSet xs,RS.RSet ys => incl xs ys | _,RS.RAll => True | RS.RAll,_ => False end.
Proof.
  destruct a,b;cbn [RS.rleb];try tauto;try (split;[discriminate|contradiction]).
  rewrite forallb_forall. split.
  - intros H x Hx. specialize (H x Hx). apply existsb_exists in H.
    destruct H as [y [Hy Heq]]. apply Z.eqb_eq in Heq;subst;exact Hy.
  - intros H x Hx. apply existsb_exists. exists x;split;[apply H,Hx|apply Z.eqb_refl].
Qed.

Lemma rs_leb_refl a : RS.rleb a a=true.
Proof. apply rs_leb_spec;destruct a;cbn;[exact I|intros x Hx;exact Hx]. Qed.

Lemma rs_leb_trans a b c : RS.rleb a b=true -> RS.rleb b c=true -> RS.rleb a c=true.
Proof.
  rewrite !rs_leb_spec. destruct a,b,c;cbn;try tauto.
  intros H G x Hx. apply G,H,Hx.
Qed.

Lemma rleb_refl a : rleb a a=true.
Proof. unfold rleb;rewrite !rs_leb_refl;reflexivity. Qed.

Lemma rleb_trans a b c : rleb a b=true -> rleb b c=true -> rleb a c=true.
Proof.
  unfold rleb;rewrite !Bool.andb_true_iff. intros [Hl Hr] [Gl Gr];split;eapply rs_leb_trans;eassumption.
Qed.

Lemma numeric_leb_refl a : Scalar.leb a a=true.
Proof. unfold Scalar.leb;rewrite rleb_refl,sleb_refl;apply Bool.orb_true_r. Qed.

Lemma numeric_leb_trans a b c : Scalar.leb a b=true -> Scalar.leb b c=true -> Scalar.leb a c=true.
Proof.
  unfold Scalar.leb;rewrite !Bool.orb_true_iff,!Bool.andb_true_iff.
  intros [Ha|[Hr Hs]] [Hb|[Gr Gs]];try (left;assumption).
  - left. eapply scalar_emptyb_down;[eapply sleb_sound;exact Hs|exact Hb].
  - right;split;[eapply rleb_trans|eapply sleb_trans];eassumption.
Qed.

Lemma cell_leb_refl a : cell_leb a a=true.
Proof.
  unfold cell_leb. rewrite numeric_leb_refl.
  destruct (may_undef a);cbn [implb Bool.andb_true_l].
  all: apply forallb_forall;intros x Hx;apply string_mem_spec,Hx.
Qed.

Lemma cell_leb_trans a b c : cell_leb a b=true -> cell_leb b c=true -> cell_leb a c=true.
Proof.
  unfold cell_leb;rewrite !Bool.andb_true_iff,!forallb_forall.
  intros [[Hu Hn] Hp] [[Gu Gn] Gp]. repeat split.
  - destruct (may_undef a),(may_undef b),(may_undef c);cbn [implb] in *;congruence.
  - eapply numeric_leb_trans;eassumption.
  - intros x Hx. apply Gp,string_mem_spec,Hp,Hx.
Qed.

Lemma cells_leb_spec a b : cells_leb a b=true <-> forall x, cell_leb (get a x) (get b x)=true.
Proof.
  unfold cells_leb;rewrite Bool.andb_true_iff. split.
  - intros [Ha Hb] x. unfold get.
    destruct (SMap.find x a) as [ca|] eqn:Hca.
    + pose proof (s_forall_find Ha Hca) as H. exact H.
    + destruct (SMap.find x b) as [cb|] eqn:Hcb;[|apply cell_leb_refl].
      pose proof (s_forall_find Hb Hcb) as H. unfold get in H;rewrite Hca in H;exact H.
  - intro H;split;unfold s_forall;apply forallb_forall;intros [x v] Hx;cbn.
    + specialize (H x). unfold get at 1 in H;rewrite (s_elements_find Hx) in H;exact H.
    + specialize (H x). unfold get at 2 in H;rewrite (s_elements_find Hx) in H;exact H.
Qed.

Lemma sleb_top a : sleb a stop=true.
Proof.
  unfold sleb,stop,itop,ctop;cbn [fi fc].
  assert (Hi:ileb (fi a) (IRange None None)=true).
  { destruct (fi a) as [|[l|] [u|]];reflexivity. }
  rewrite Hi. cbn. apply cleb_complete;intros z _;apply ctop_sound.
Qed.

Lemma pair_leb_refl a : pair_leb a a=true.
Proof. unfold pair_leb;rewrite !sleb_refl;reflexivity. Qed.

Lemma pair_leb_top a : pair_leb a pair_top=true.
Proof. unfold pair_leb,pair_top;cbn [sum_info diff_info];rewrite !sleb_top;reflexivity. Qed.

Lemma pair_leb_trans a b c : pair_leb a b=true -> pair_leb b c=true -> pair_leb a c=true.
Proof.
  unfold pair_leb;rewrite !Bool.andb_true_iff. intros [Hs Hd] [Gs Gd];split;eapply sleb_trans;eassumption.
Qed.

Lemma r_elements_find {A} (m : RMap.t A) x v : In (x,v) (RMap.elements m) -> RMap.find x m=Some v.
Proof.
  intro H. apply RMap.find_1,RMap.elements_2. apply InA_alt.
  exists (x,v);split;[split;[split;reflexivity|reflexivity]|exact H].
Qed.
Arguments r_elements_find {A m x v} _.

Lemma r_forall_find {A} f (m : RMap.t A) k v :
  r_forall f m=true -> RMap.find k m=Some v -> f k v=true.
Proof.
  intros H Hf. apply RMap.find_2,RMap.elements_1 in Hf.
  apply InA_alt in Hf. destruct Hf as [[[x y] u] [He Hin]].
  destruct k as [a b]. change ((a=x /\ b=y) /\ v=u) in He.
  destruct He as [[-> ->] ->]. unfold r_forall in H;rewrite forallb_forall in H.
  exact (H ((x,y),u) Hin).
Qed.
Arguments r_forall_find {A f m k v} _ _.

Lemma pairs_leb_spec a b : pairs_leb a b=true <->
  forall x y, pair_leb (get_pair a x y) (get_pair b x y)=true.
Proof.
  unfold pairs_leb. split.
  - intros H x y. unfold get_pair at 2. destruct (RMap.find (x,y) b) as [d|] eqn:Hd;
      [exact (r_forall_find H Hd)|apply pair_leb_top].
  - intro H. unfold r_forall;apply forallb_forall;intros [[x y] d] Hd;cbn.
    specialize (H x y). unfold get_pair at 2 in H;rewrite (r_elements_find Hd) in H;exact H.
Qed.

Lemma memory_leb_spec a b : memory_leb a b=true <->
  (forall x, cell_leb (get (env a) x) (get (env b) x)=true) /\
  (forall x y, pair_leb (get_pair (relational a) x y) (get_pair (relational b) x y)=true).
Proof. unfold memory_leb;rewrite Bool.andb_true_iff,cells_leb_spec,pairs_leb_spec;reflexivity. Qed.

Lemma memory_leb_refl a : memory_leb a a=true.
Proof. apply memory_leb_spec;split;intros;[apply cell_leb_refl|apply pair_leb_refl]. Qed.

Lemma memory_leb_trans a b c : memory_leb a b=true -> memory_leb b c=true -> memory_leb a c=true.
Proof.
  rewrite !memory_leb_spec. intros [Hc Hp] [Gc Gp];split;intros;
    [eapply cell_leb_trans|eapply pair_leb_trans];eauto.
Qed.

Lemma state_leb_refl a : Memory.leb a a=true.
Proof. destruct a;[apply memory_leb_refl|reflexivity]. Qed.

Lemma state_leb_trans a b c : Memory.leb a b=true -> Memory.leb b c=true -> Memory.leb a c=true.
Proof.
  destruct a as [a|],b as [b|],c as [c|];cbn [Memory.leb];try discriminate;try reflexivity.
  apply memory_leb_trans.
Qed.

Lemma filter_bounded_above w a e b : Memory.leb (Backward.filter w e b a) a=true.
Proof. apply filter_leb_self,state_leb_refl. Qed.

Lemma inormalize_id i : interval_valid i -> inormalize i=i.
Proof.
  destruct i as [|[l|] [u|]];cbn [interval_valid inormalize];try reflexivity.
  intro H;rewrite (proj2 (Z.leb_le l u) H);reflexivity.
Qed.

Lemma ileb_complete_valid i j : interval_valid i -> interval_le i j -> ileb i j=true.
Proof.
  intros Hi Hle. destruct (inormalize_inhabited i) as [He|Hnonempty];
    rewrite (inormalize_id i Hi) in *.
  - subst;reflexivity.
  - apply ileb_complete_nonempty;assumption.
Qed.

Lemma cjoin_upper a b : cleb a (cjoin a b)=true /\ cleb b (cjoin a b)=true.
Proof. split;apply cleb_complete;intros z Hz;apply cjoin_sound;auto. Qed.

Lemma ijoin_upper a b : interval_valid a -> interval_valid b ->
  ileb a (ijoin a b)=true /\ ileb b (ijoin a b)=true.
Proof. intros Ha Hb;split;apply ileb_complete_valid;try assumption;intros z Hz;apply ijoin_sound;auto. Qed.

Lemma sjoin_upper a b : interval_valid (fi a) -> interval_valid (fi b) ->
  sleb a (sjoin a b)=true /\ sleb b (sjoin a b)=true.
Proof.
  intros Ha Hb. destruct (@ijoin_upper (fi a) (fi b) Ha Hb) as [Hi Gi],(cjoin_upper (fc a) (fc b)) as [Hc Gc].
  unfold sleb,sjoin;cbn [fi fc];rewrite Hi,Gi,Hc,Gc;auto.
Qed.
