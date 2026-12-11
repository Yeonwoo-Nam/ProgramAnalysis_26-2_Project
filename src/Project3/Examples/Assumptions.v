From DAnalyzer.Project3.Executable Require Import Soundness.
From DAnalyzer.Project3.Skeleton Require Import Interpreter.
From DAnalyzer.Project3.Examples Require Import VerifiedExamples.

(* Project 3: executable checked analysis; these are closed under the global
   context, independently of the specification's classical abstractions. *)
(* Assumptions audit; no executable definitions or lemma declarations. *)

Print Assumptions Project3.Skeleton.Interpreter.concrete_eval_sound.
Print Assumptions Project3.Skeleton.Interpreter.concrete_step_sound.
Print Assumptions Project3.Skeleton.Interpreter.execute_reachable.
Print Assumptions Project3.Executable.Scalar.reduce_sound.
Print Assumptions Project3.Executable.Scalar.restrict_reductive.
Print Assumptions Project3.Executable.Scalar.cap_residue_set_sound.
Print Assumptions Project3.Executable.Scalar.cap_residue_set_bounded.
Print Assumptions Project3.Executable.Scalar.widen_with_sound.
Print Assumptions Project3.Executable.Backward.filter_sound.
Print Assumptions Project3.Executable.Backward.filter_reductive.
Print Assumptions Project3.Executable.Affine.substituted_pair_sound.
Print Assumptions Project3.Executable.Transfer.jump_edges_sound.
Print Assumptions Project3.Executable.Transfer.local_simulation.
Print Assumptions Project3.Executable.Check.check_invariant_sound.
Print Assumptions Project3.Executable.WideningLaws.widening_stabilizes.
Print Assumptions Project3.Executable.WideningLaws.residue_widen_progress.
Print Assumptions Project3.Executable.WideningLaws.state_widen_decreases.
Print Assumptions Project3.Executable.SolverCorrect.solve_correct.
Print Assumptions Project3.Executable.Solver.work_order_wf.
Print Assumptions Project3.Executable.Solver.solve_stabilizes.
Print Assumptions Project3.Executable.Narrowing.narrow_interval_sandwich.
Print Assumptions Project3.Executable.Narrowing.narrow_residue_set_spec.
Print Assumptions Project3.Executable.Narrowing.residue_narrowing_stabilizes.
Print Assumptions Project3.Executable.Narrowing.narrow_invariant_sandwich.
Print Assumptions Project3.Executable.Narrowing.narrowing_stabilizes.
Print Assumptions Project3.Executable.Narrowing.narrow_invariant_decreases.
Print Assumptions Project3.Executable.Narrowing.narrow_stabilizes.
Print Assumptions Project3.Executable.Narrowing.narrow_sound.
Print Assumptions Project3.Executable.Narrowing.narrow_reductive.
Print Assumptions Project3.Executable.NarrowingWorklist.narrow_unchanged_spec.
Print Assumptions Project3.Executable.NarrowingWorklist.narrow_state_idempotent.
Print Assumptions Project3.Executable.NarrowingWorklist.incoming_at_exact.
Print Assumptions Project3.Executable.NarrowingWorklist.predecessor_index_correct.
Print Assumptions Project3.Executable.NarrowingWorklist.indexed_incoming_exact.
Print Assumptions Project3.Executable.NarrowingWorklist.narrowing_order_wf.
Print Assumptions Project3.Executable.NarrowingWorklist.narrow_work_loop_empty.
Print Assumptions Project3.Executable.NarrowingWorklist.narrow_stabilizes.
Print Assumptions Project3.Executable.NarrowingWorklist.narrow_sound.
Print Assumptions Project3.Executable.NarrowingWorklist.narrow_reductive.
Print Assumptions analyze_widening_inductive.
Print Assumptions analyze_valid_total.
Print Assumptions analyze_unknown_iff_invalid.
Print Assumptions analyze_checked_sound.
Print Assumptions analyze_absence_sound.
Print Assumptions analyze4_checked_sound.
Print Assumptions analyze4_absence_sound.
Print Assumptions analyze4_locations_sound.
Print Assumptions verified_zero_absence.
Print Assumptions verified_missing_successor_rejected.
