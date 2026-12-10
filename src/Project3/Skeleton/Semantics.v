From DAnalyzer.Project3.Skeleton Require Export ControlFlow.
From DAnalyzer.Common Require Export InputRange.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Definitions. *)

Inductive value := Int (z : Z) | Loc (x : string).

Definition memory := string -> option value.

Definition empty : memory := fun _ => None.

Definition update (m : memory) x v : memory :=
  fun y => if string_dec y x then Some v else m y.

Definition binary w op x y := match op with
| Add => wrap w (x+y) | Sub => wrap w (x-y) | Mul => wrap w (x*y)
| Eq => if Z.eqb x y then 1 else 0
| Ne => if Z.eqb x y then 0 else 1
| Lt => if Z.ltb x y then 1 else 0
| Gt => if Z.ltb y x then 1 else 0
| Le => if Z.leb x y then 1 else 0
| Ge => if Z.leb y x then 1 else 0 end.

Inductive eval (w : Z) (m : memory) : expr -> value -> Prop :=
| ELit z : eval w m (Lit z) (Int z)
| EVar x v : m x=Some v -> eval w m (Var x) v
| EAddr x : eval w m (Addr x) (Loc x)
| EDeref x y v : m x=Some (Loc y) -> m y=Some v -> eval w m (Deref x) v
| EInput z : word w z /\ input_range z -> eval w m Input (Int z)
| ENeg a z : eval w m a (Int z) -> eval w m (Neg a) (Int (wrap w (-z)))
| EPos a z : eval w m a (Int z) -> eval w m (Pos a) (Int z)
| EBinary op a b x y : eval w m a (Int x) -> eval w m b (Int y) ->
    eval w m (Binary op a b) (Int (binary w op x y)).

Definition truth (b : bool) (z : Z) := if b then z<>0 else z=0.

Inductive step w (c : code) : point * memory -> point * memory -> Prop :=
| StepSet p x e q m v : fetch p c=Some (ISet x e q) -> eval w m e v ->
    step w c (p,m) (q,update m x v)
| StepWrite p x e q m y v : fetch p c=Some (IWrite x e q) ->
    m x=Some (Loc y) -> eval w m e v -> step w c (p,m) (q,update m y v)
| StepNop p q m : fetch p c=Some (INop q) -> step w c (p,m) (q,m)
| StepTest p e yes no m b z : fetch p c=Some (ITest e yes no) ->
    eval w m e (Int z) -> truth b z ->
    step w c (p,m) ((if b then yes else no),m)
| StepJump p e m z : fetch p c=Some (IJump e) -> eval w m e (Int z) -> jump_allowed c e z ->
    step w c (p,m) (dispatch c z,m).

Inductive reachable w c entry : point * memory -> Prop :=
| ReachEntry : reachable w c entry (entry,empty)
| ReachStep s t : reachable w c entry s -> step w c s t -> reachable w c entry t.

Definition P1 (m : memory) := exists x z, m x=Some (Int z) /\ z mod 260401=123.

Definition P2 (m : memory) := exists x y z t, x<>y /\ m x=Some (Int z) /\
  m y=Some (Int t) /\ z+t=123.

(* A semantic fault is distinct from a successful transition. Earlier states
   remain reachable, and no theorem below identifies faults with absence. *)
Definition expression_fault w m e := ~exists v, eval w m e v.

(* Lemmas and theorems. *)

Lemma update_same m x v : update m x v x=Some v.
Proof. unfold update; destruct (string_dec x x); congruence. Qed.

Lemma update_other m x y v : y<>x -> update m x v y=m y.
Proof. intro H; unfold update; destruct (string_dec y x); congruence. Qed.

Lemma step_source_in w c p m q n : step w c (p,m) (q,n) -> In p (points c).
Proof. intro H; inversion H; subst; right; eapply fetch_in; eauto. Qed.

Theorem inductive_invariant w c entry (I : point -> memory -> Prop) :
  I entry empty ->
  (forall p m q m', I p m -> step w c (p,m) (q,m') -> I q m') ->
  forall p m, reachable w c entry (p,m) -> I p m.
Proof.
  intros Hinit Hstep p m H. remember (p,m) as s eqn:E. revert p m E.
  induction H; intros p m E; inversion E; subst; [exact Hinit|].
  destruct s as [q n]. eapply Hstep; [eapply IHreachable;reflexivity|exact H0].
Qed.
