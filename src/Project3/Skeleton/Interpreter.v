From DAnalyzer.Project3.Skeleton Require Export Semantics.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Test oracle: input is explicit, so independent reads consume distinct list
   entries in the same left-to-right order as the skeleton interpreter. *)

(* Definitions. *)

Fixpoint concrete_eval w (m : memory) e input : option (value * list Z) := match e with
| Lit z => Some (Int z,input)
| Var x => option_map (fun v => (v,input)) (m x)
| Addr x => Some (Loc x,input)
| Deref x => match m x with
    | Some (Loc y) => option_map (fun v => (v,input)) (m y) | _ => None end
| Input => match input with
    | [] => None | z::zs => if wordb w z && inputb z then Some (Int z,zs) else None end
| Neg a => match concrete_eval w m a input with
    | Some (Int z,rest) => Some (Int (wrap w (-z)),rest) | _ => None end
| Pos a => match concrete_eval w m a input with
    | Some (Int z,rest) => Some (Int z,rest) | _ => None end
| Binary op a b => match concrete_eval w m a input with
    | Some (Int x,rest) => match concrete_eval w m b rest with
        | Some (Int y,rest') => Some (Int (binary w op x y),rest') | _ => None end
    | _ => None end
end.

Definition concrete_step w c (s : point*memory) input :=
  let '(p,m):=s in match fetch p c with
  | None => None
  | Some (ISet x e q) => match concrete_eval w m e input with
      | Some(v,rest) => Some ((q,update m x v),rest) | None => None end
  | Some (IWrite x e q) => match m x with
      | Some (Loc y) => match concrete_eval w m e input with
          | Some(v,rest) => Some ((q,update m y v),rest) | None => None end
      | _ => None end
  | Some (INop q) => Some ((q,m),input)
  | Some (ITest e yes no) => match concrete_eval w m e input with
      | Some(Int z,rest) => Some (((if Z.eqb z 0 then no else yes),m),rest)
      | _ => None end
  | Some (IJump e) => match concrete_eval w m e input with
      | Some(Int z,rest) =>
          if jump_allowedb c e z then Some ((dispatch c z,m),rest) else None
      | _ => None end
  end.

Inductive stop_reason := Finished | FaultOrInputExhausted | ExecutionBudgetExhausted.

Record execution := Execution {
  execution_trace : list (point*memory);
  remaining_input : list Z;
  stopped : stop_reason
}.

(* This bounded concrete test oracle uses a small structural fuel. The
   production abstract solver instead terminates by its stabilization rank. *)
Fixpoint execute (fuel : nat) w c (s : point*memory) input :=
  if point_eqb (fst s) End then Execution [s] input Finished else
  match fuel with
  | O => Execution [s] input ExecutionBudgetExhausted
  | S n => match concrete_step w c s input with
    | None => Execution [s] input FaultOrInputExhausted
    | Some(t,rest) => let r:=execute n w c t rest in
        Execution (s::execution_trace r) (remaining_input r) (stopped r)
    end
  end.

(* Lemmas and theorems. *)

Theorem concrete_eval_sound w m e input v rest :
  concrete_eval w m e input=Some(v,rest) -> eval w m e v.
Proof.
  revert input v rest. induction e;intros input v rest H;cbn [concrete_eval] in H.
  - inversion H;subst;constructor.
  - destruct (m x) eqn:Hx;[|discriminate]. inversion H;subst;constructor;assumption.
  - inversion H;subst;constructor.
  - destruct (m x) as [[z|y]|] eqn:Hx;try discriminate.
    destruct (m y) eqn:Hy;[|discriminate]. inversion H;subst;econstructor;eauto.
  - destruct input as [|z zs];[discriminate|]. destruct (wordb w z && inputb z) eqn:Hz;[|discriminate].
    inversion H;subst;constructor.
    now rewrite <- wordb_spec, <- inputb_spec, <- Bool.andb_true_iff.
  - destruct (concrete_eval w m e input) as [[[z|x] tail]|] eqn:He;try discriminate.
    inversion H;subst;constructor;eapply IHe;exact He.
  - destruct (concrete_eval w m e input) as [[[z|x] tail]|] eqn:He;try discriminate.
    inversion H;subst;constructor;eapply IHe;exact He.
  - destruct (concrete_eval w m e1 input) as [[[x|l] tail]|] eqn:H1;try discriminate.
    destruct (concrete_eval w m e2 tail) as [[[y|l] tail']|] eqn:H2;try discriminate.
    inversion H;subst;econstructor;[eapply IHe1;exact H1|eapply IHe2;exact H2].
Qed.

Theorem concrete_step_sound w c s input t rest :
  concrete_step w c s input=Some(t,rest) -> step w c s t.
Proof.
  destruct s as [p m]. unfold concrete_step. destruct (fetch p c) as [i|] eqn:Hi;[|discriminate].
  destruct i;cbn;intro H.
  - destruct (concrete_eval w m e input) as [[v tail]|] eqn:He;[|discriminate].
    inversion H;subst;eapply StepSet;eauto using concrete_eval_sound.
  - destruct (m x) as [[z|y]|] eqn:Hx;try discriminate.
    destruct (concrete_eval w m e input) as [[v tail]|] eqn:He;[|discriminate].
    inversion H;subst;eapply StepWrite;eauto using concrete_eval_sound.
  - inversion H;subst;eapply StepNop;exact Hi.
  - destruct (concrete_eval w m e input) as [[[z|l] tail]|] eqn:He;try discriminate.
    inversion H;subst. destruct (Z.eqb z 0) eqn:Hz.
    + eapply StepTest with (b:=false) (z:=z);eauto using concrete_eval_sound.
      apply Z.eqb_eq,Hz.
    + eapply StepTest with (b:=true) (z:=z);eauto using concrete_eval_sound.
      apply Z.eqb_neq,Hz.
  - destruct (concrete_eval w m e input) as [[[z|l] tail]|] eqn:He;try discriminate.
    destruct (jump_allowedb c e z) eqn:Ha;[|discriminate].
    inversion H;subst;eapply StepJump.
    + exact Hi.
    + eapply concrete_eval_sound; exact He.
    + now apply jump_allowedb_spec.
Qed.

Theorem execute_reachable fuel w c entry s input : reachable w c entry s ->
  forall t,In t (execution_trace (execute fuel w c s input)) -> reachable w c entry t.
Proof.
  revert s input. induction fuel;intros s input Hreach t Hin;cbn [execute] in Hin;
    destruct (point_eqb (fst s) End);cbn [execution_trace] in Hin.
  all: try (destruct Hin as [<-|[]];exact Hreach).
  destruct (concrete_step w c s input) as [[q rest]|] eqn:Hstep;cbn [execution_trace] in Hin.
  - destruct Hin as [<-|Hin];[exact Hreach|].
    eapply IHfuel;[eapply ReachStep;[exact Hreach|eapply concrete_step_sound;exact Hstep]|exact Hin].
  - destruct Hin as [<-|[]];exact Hreach.
Qed.
