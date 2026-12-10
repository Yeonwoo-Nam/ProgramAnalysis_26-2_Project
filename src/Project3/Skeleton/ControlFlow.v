From DAnalyzer.Project3.Skeleton Require Export Syntax.
From Stdlib Require Import FMapAVL FMapFacts OrderedTypeEx.
Import ListNotations.
Set Implicit Arguments.

(* Definitions. *)

Inductive instruction :=
| ISet (x : string) (e : expr) (next : point)
| IWrite (x : string) (e : expr) (next : point)
| INop (next : point)
| ITest (e : expr) (yes no : point)
| IJump (e : expr).

Module PointKey := PairOrderedType Z_as_OT Z_as_OT.
Module PMap := FMapAVL.Make(PointKey).
Module PF := WFacts_fun PointKey PMap.
Module JumpMap := FMapAVL.Make(String_as_OT).
Module JumpFacts := WFacts_fun String_as_OT JumpMap.

Definition point_key p : Z*Z := match p with
| Normal l => (0,l) | Ghost l => (1,l) | End => (2,0) end.

Definition key_point (k : Z*Z) := let '(tag,l):=k in
  if Z.eqb tag 0 then Normal l else if Z.eqb tag 1 then Ghost l else End.

Lemma point_key_roundtrip p : key_point (point_key p)=p.
Proof. destruct p;reflexivity. Qed.

Lemma point_key_injective p q : point_key p=point_key q -> p=q.
Proof. intro H. apply (f_equal key_point) in H. now rewrite !point_key_roundtrip in H. Qed.

Fixpoint compile_entries c exit : list (point * instruction) := match c with
| Assign l x e => [(Normal l, ISet x e exit)]
| Store l x e => [(Normal l, IWrite x e exit)]
| Sequence l a b => (Normal l,INop (Normal (label a))) ::
    compile_entries a (Normal (label b)) ++ compile_entries b exit
| Conditional l e a b =>
    (Normal l,ITest e (Normal (label a)) (Normal (label b))) ::
    compile_entries a exit ++ compile_entries b exit
| Repeat l body g e => (Normal l,INop (Normal (label body))) ::
    (Ghost g,ITest e (Normal (label body)) exit) :: compile_entries body (Ghost g)
| Goto l e => [(Normal l,IJump e)] end.

Fixpoint fetch_entries (p : point) (c : list (point * instruction)) := match c with
| [] => None
| (q,i)::cs => if point_eq_dec p q then Some i else fetch_entries p cs end.

Definition index_entries (entries : list (point * instruction)) :=
  fold_right (fun '(p,i) index => PMap.add (point_key p) i index)
             (PMap.empty instruction) entries.

Lemma index_entries_spec entries p :
  PMap.find (point_key p) (index_entries entries)=fetch_entries p entries.
Proof.
  induction entries as [|[q i] entries IH];cbn [index_entries fold_right fetch_entries].
  - apply PF.empty_o.
  - destruct (point_eq_dec p q) as [->|Hne].
    + apply PF.add_eq_o;split;reflexivity.
    + rewrite PF.add_neq_o;[exact IH|].
      intros [Htag Hlabel];apply Hne,point_key_injective.
      destruct p,q;cbn in *;congruence.
Qed.

Record code := Code {
  code_entries :> list (point * instruction);
  code_index : PMap.t instruction;
  code_index_correct : forall p,
    PMap.find (point_key p) code_index=fetch_entries p code_entries;
  jump_literals : JumpMap.t (option (list Z))
}.

Definition compile c exit : code :=
  let entries := compile_entries c exit in
  @Code entries (index_entries entries) (index_entries_spec entries) (JumpMap.empty _).

Fixpoint signed_literal e : option Z := match e with
| Lit z => Some z | Pos a => signed_literal a
| Neg a => option_map Z.opp (signed_literal a) | _ => None end.

Fixpoint assigned_literals x (entries : list (point * instruction)) values : option (list Z) := match entries with
| [] => Some values
| (_,ISet y e _)::rest =>
    if string_dec x y then
      match signed_literal e with
      | Some z => assigned_literals x rest
          (if existsb (Z.eqb z) values then values else z::values)
      | None => None
      end
    else assigned_literals x rest values
| _::rest => assigned_literals x rest values
end.

Definition collect_jumps (c : code) :=
  fold_left (fun index binding =>
    match snd binding with
    | IJump (Var x) =>
        if JumpMap.mem x index then index
        else JumpMap.add x (assigned_literals x (code_entries c) []) index
    | _ => index
    end) c (JumpMap.empty (option (list Z))).

Definition compile4 program exit : code :=
  let c := compile program exit in
  @Code (code_entries c) (code_index c) (code_index_correct c) (collect_jumps c).

Definition variable_jump_literals (c : code) e := match e with
| Var x => match JumpMap.find x (jump_literals c) with Some values => values | None => None end
| _ => None
end.

Definition jump_allowed c e z := match variable_jump_literals c e with
| Some values => In z values | None => True end.

Definition jump_allowedb c e z := match variable_jump_literals c e with
| Some values => existsb (Z.eqb z) values | None => true end.

Lemma jump_allowedb_spec c e z : jump_allowedb c e z=true <-> jump_allowed c e z.
Proof.
  unfold jump_allowed,jump_allowedb; destruct (variable_jump_literals c e).
  - rewrite existsb_exists. setoid_rewrite Z.eqb_eq. split.
    + intros [v [Hv <-]]. exact Hv.
    + intros Hz. exists z. auto.
  - tauto.
Qed.

Lemma assigned_literals_keep x entries acc values :
  assigned_literals x entries acc=Some values -> incl acc values.
Proof.
  revert acc. induction entries as [|[p i] rest IH]; intros acc H z Hz.
  - cbn in H. now inversion H; subst.
  - destruct i; cbn [assigned_literals] in H; try (eapply IH; eassumption).
    destruct (string_dec x x0); [|eapply IH; eassumption].
    destruct (signed_literal e); [|discriminate].
    eapply IH; [exact H|]. destruct (existsb _ _); simpl; auto.
Qed.

Lemma assigned_literals_cover x entries acc values p e q :
  assigned_literals x entries acc=Some values -> In (p,ISet x e q) entries ->
  exists z, signed_literal e=Some z /\ In z values.
Proof.
  revert acc. induction entries as [|[r i] rest IH]; intros acc H Hin; [contradiction|].
  destruct i; cbn [assigned_literals] in H;
    try (destruct Hin as [Heq|Hin]; [discriminate|eapply IH; eassumption]).
  destruct (string_dec x x0) as [->|Hne].
  - destruct (signed_literal e0) as [z|] eqn:He; [|discriminate].
    destruct Hin as [Heq|Hin].
    + inversion Heq; subst. exists z. split; [exact He|].
      eapply assigned_literals_keep; [exact H|].
      destruct (existsb (Z.eqb z) acc) eqn:Hz; [|now left].
      apply existsb_exists in Hz. destruct Hz as [k [Hk Hzk]].
      apply Z.eqb_eq in Hzk. now subst.
    + eapply IH; eassumption.
  - destruct Hin as [Heq|Hin]; [exfalso; apply Hne; congruence|eapply IH; eassumption].
Qed.

Lemma collect_jumps_valid c x values :
  JumpMap.find x (collect_jumps c)=Some (Some values) ->
  assigned_literals x (code_entries c) []=Some values.
Proof.
  unfold collect_jumps.
  assert (H:forall (entries : list (point * instruction)) (table : JumpMap.t (option (list Z))),
    (JumpMap.find x table=Some (Some values) ->
      assigned_literals x (code_entries c) []=Some values) ->
    JumpMap.find x
      (fold_left (fun index binding =>
        match snd binding with
        | IJump (Var y) => if JumpMap.mem y index then index
            else JumpMap.add y (assigned_literals y (code_entries c) []) index
        | _ => index end) entries table)=Some (Some values) ->
    assigned_literals x (code_entries c) []=Some values).
  { induction entries as [|[p i] rest IH]; intros table Htable.
    - exact Htable.
    - cbn [fold_left snd]. destruct i; try (now apply IH).
      destruct e; try (now apply IH). destruct (JumpMap.mem x0 table); [now apply IH|].
      apply IH. destruct (string_dec x0 x) as [->|Hne].
      + rewrite JumpFacts.add_eq_o by reflexivity. congruence.
      + rewrite JumpFacts.add_neq_o by exact Hne. exact Htable. }
  apply H. now rewrite JumpFacts.empty_o.
Qed.

Definition fetch (p : point) (c : code) := PMap.find (point_key p) (code_index c).

Lemma fetch_spec p c : fetch p c = fetch_entries p c.
Proof. apply code_index_correct. Qed.

Definition points (c : code) := End :: map fst c.

Definition dispatch (c : code) n :=
  match fetch (Normal n) c with Some _ => Normal n | None =>
  match fetch (Ghost n) c with Some _ => Ghost n | None => End end end.

Fixpoint unique_Z_from (seen : PMap.t unit) xs := match xs with
| [] => true
| x::xs =>
    let key := point_key (Normal x) in
    negb (PMap.mem key seen) && unique_Z_from (PMap.add key tt seen) xs
end.

Definition unique_Z xs := unique_Z_from (PMap.empty unit) xs.

Definition validate w c :=
  let ls := labels c in
  supported_width w && unique_Z ls &&
  forallb (fun l => Z.ltb 0 l && wordb w l) ls && valid_literals w c.

(* Lemmas and theorems. *)

Lemma unique_Z_from_spec seen xs :
  unique_Z_from seen xs=true <->
  NoDup xs /\ (forall x, In x xs -> PMap.mem (point_key (Normal x)) seen=false).
Proof.
  revert seen; induction xs as [|x xs IH]; intro seen; cbn [unique_Z_from In].
  - split; [intro; split; [constructor|tauto]|reflexivity].
  - rewrite Bool.andb_true_iff, Bool.negb_true_iff, IH.
    assert (Hadded:PMap.mem (point_key (Normal x))
      (PMap.add (point_key (Normal x)) tt seen)=true).
    { apply PF.add_eq_b; split; reflexivity. }
    split.
    + intros [Hx [Hnd Htail]]; split.
      * constructor; [intro Hin; specialize (Htail x Hin); congruence|exact Hnd].
      * intros y [<-|Hin]; [exact Hx|].
        destruct (Z.eq_dec x y) as [<-|Hne]; [exact Hx|].
        specialize (Htail y Hin). rewrite PF.add_neq_b in Htail;
          [exact Htail|intros [_ Heq]; cbn in Heq; congruence].
    + intros [Hnd Hnone]. inversion Hnd as [|? ? Hnot Htail]; subst.
      split; [apply Hnone; left; reflexivity|split; [exact Htail|]].
      intros y Hy. rewrite PF.add_neq_b by (intros [_ Heq]; cbn in Heq; subst y; contradiction).
      apply Hnone; right; exact Hy.
Qed.

Lemma unique_Z_spec xs : unique_Z xs=true <-> NoDup xs.
Proof.
  unfold unique_Z; rewrite unique_Z_from_spec.
  split; [tauto|]. intro H; split; [exact H|intros; apply PF.empty_a].
Qed.

Lemma fetch_in p c i : fetch p c=Some i -> In p (map fst c).
Proof.
  rewrite fetch_spec. generalize (code_entries c).
  induction l as [|[q j] cs IH]; cbn; [discriminate|].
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
  setoid_rewrite fetch_spec.
  destruct c; cbn [Syntax.label compile code_entries compile_entries fetch_entries]; match goal with
  | |- context [point_eq_dec ?p ?q] => destruct (point_eq_dec p q)
  end; eauto; contradiction.
Qed.
