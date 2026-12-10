From DAnalyzer.Project3.Executable Require Import Soundness.
From DAnalyzer.Project3.Skeleton Require Import Interpreter.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

(* Definitions. *)

Definition checked_empty r := match r with Checked _ [] _ _ => true | _ => false end.

Definition checked_nonempty r := match r with Checked _ (_::_) _ _ => true | _ => false end.

Definition zero_program := Assign 1 "x" (Lit 0).

Definition marked_program := Assign 1 "x" (Lit 123).

(* Lemmas and theorems. *)

Example verified_zero_absence : checked_empty (analyze 63 3 default_residue_policy false zero_program)=true.
Proof.
  cbn -[solve_loop]. unfold solve.
  repeat (rewrite solve_loop_equation; cbn -[solve_loop]).
  reflexivity.
Qed.

Example verified_watermark_candidate : checked_nonempty (analyze 63 3 default_residue_policy false marked_program)=true.
Proof.
  cbn -[solve_loop]. unfold solve.
  repeat (rewrite solve_loop_equation; cbn -[solve_loop]).
  reflexivity.
Qed.

Example verified_width_failure : analyze 64 3 default_residue_policy false marked_program=Unknown InvalidProgram.
Proof. vm_compute. reflexivity. Qed.

Example verified_missing_successor_rejected :
  check_invariant 63 (compile marked_program End) (Normal 1) ["x"]
    (put (PMap.empty abstract_memory) (Normal 1) (initial ["x"]))=false.
Proof. vm_compute. reflexivity. Qed.

Example verified_wrap_maximum : binary 63 Add 4611686018427387903 1 = -4611686018427387904.
Proof. vm_compute. reflexivity. Qed.

Example project4_exact_addition :
  binary exact_width Add 4611686018427387903 1 = 4611686018427387904.
Proof. vm_compute. reflexivity. Qed.

Example project4_scale_exit_bound :
  inverse_scale 2 (projection Lt false (iconst 5))=IRange (Some 3) None.
Proof. vm_compute. reflexivity. Qed.

Example project4_variable_jump_targets :
  let program := Sequence 1 (Assign 2 "r" (Pos (Lit 6)))
    (Sequence 3 (Goto 4 (Var "r")) (Repeat 5 (Assign 7 "x" (Lit 0)) 6 (Lit 0))) in
  jump_destinations (compile4 program End) (Var "r")=[Ghost 6].
Proof. vm_compute. reflexivity. Qed.

Example verified_reads_are_independent :
  concrete_eval 63 empty (Binary Ne Input Input) [124;260523]=Some(Int 1,[]).
Proof. vm_compute. reflexivity. Qed.

Example verified_input_descriptor :
  numbers (evaluate 31 (SMap.empty cell) Input) = input_value /\
  numbers (evaluate 63 (SMap.empty cell) Input) = input_value.
Proof. vm_compute. split; reflexivity. Qed.

Example verified_input_excludes_p1 : possible_p1 input_value = false.
Proof. vm_compute. reflexivity. Qed.

Example verified_repeat_body_first :
  stopped (execute 8 63 (compile (Repeat 1 (Assign 2 "x" (Lit 7)) 3 (Lit 0)) End)
    (Normal 1,empty) [])=Finished.
Proof. vm_compute. reflexivity. Qed.
