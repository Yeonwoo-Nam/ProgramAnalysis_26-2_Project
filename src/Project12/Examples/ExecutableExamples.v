From DAnalyzer.Project12.Watermark Require Import Domain.
From DAnalyzer.Project12.Examples Require Import Examples WatermarkExamples.
Import ListNotations.
Open Scope Z_scope.
Definition test_vars := [X;Y;Ptr].
Definition finite_zero := FState (fun _ => rconst 0) (fun _ => sconst 0).
Definition finite_top := water_top.
Example computed_join_retains_even : smemb (sjoin (sconst 122) (sconst 124)) 123=false.
Proof. vm_compute. reflexivity. Qed.
Definition copy_result := assign_op example_memory test_vars Y (EVar X) finite_top.
Example computed_copy_even : smemb (numeric copy_result (TSum X Y)) 123=false.
Proof. vm_compute. reflexivity. Qed.
Example computed_copy_difference : scalar_single (numeric copy_result (TDiff X Y))=Some 0.
Proof. vm_compute. reflexivity. Qed.
Definition even_input := EMul (EInt 2) ERead.
Definition even_result := assign_op example_memory test_vars Y even_input
  (assign_op example_memory test_vars X even_input finite_top).
Example computed_even_pair : smemb (numeric even_result (TSum X Y)) 123=false.
Proof. vm_compute. reflexivity. Qed.
Definition pointer_state := assign_op example_memory test_vars Ptr (EAddr X) finite_zero.
Definition store_result := store_op example_memory test_vars Ptr (EInt 7) pointer_state.
Example computed_alias_store : scalar_single (vs (get_var test_vars store_result X))=Some 7.
Proof. vm_compute. reflexivity. Qed.
Example computed_alias_deref : scalar_single (vs (eval_expr example_memory test_vars store_result (EDeref Ptr)))=Some 7.
Proof. vm_compute. reflexivity. Qed.
Example computed_false_guard : assume_op example_memory test_vars (EInt 0) true finite_top = water_bottom.
Proof. vm_compute. reflexivity. Qed.
Example computed_impossible_target : target_op example_memory test_vars (EInt 8) 9 finite_top = water_bottom.
Proof. vm_compute. reflexivity. Qed.
