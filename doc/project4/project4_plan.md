# Project 4 analyzer changes

Implement exact integer transfers and finite variable-jump targets first. Use
the resulting semantics to tighten the existing guard and assignment
transfers. Profile the worklist and pair representation before changing their
data structures. [Project 4 instructions](../../instruction.md)

The analyzer uses dependency ancestry for cyclic residue widening in both
Project 3 and Project 4. The implementation and release measurements are
recorded in [Project 4 benchmark results](results.md).

## Exact integers and proof hypotheses

Give the Project 4 evaluator mathematical integer semantics. Reuse the
extracted runtime's checked machine fast path and exact fallback. Remove
word-range restrictions from the abstract transfers, so an unbounded interval
stays unbounded and the existing rule for `x := x + k` can always translate
stored pair sums and differences on successful assignments. For an affine
assignment, normalize the right-hand side, substitute it for the assigned
variable in each affected sum and difference, and bound the resulting form in
the incoming state. For instance, `z := 2*x - y + 7` gives `z + y = 2*x + 7`.
[Word semantics](../../src/Project3/Skeleton/Semantics.v#L18) ·
[Integer runtime](../../watercheck/verified_core/int_runtime.ml) ·
[Affine substitution](../../src/Project3/Executable/Affine.v)

Put the fewer-than-50 variable bound, guard form and RHS write restriction,
literal-only writes to jump variables, exclusion of their addresses, and
initialization before reads in `project4_conditions program : Prop`.
Model each `readInt` independently in `[124, 260523]`. Prove that every
concrete P1 or P2 witness in a reachable exact-integer state yields the
corresponding labels and variables in the result. This also gives watermark
absence from an empty result.

```coq
Theorem analyze4_sound (program : cmd) (p : point) (m : memory) :
  project4_conditions program ->
  reachable_Z program (p, m) ->
  covers_watermark_locations (analyze4 program) p m.
```

The theorem consumes the hypotheses in Rocq. The extracted entry point takes
the program and solver settings and computes the tables used by the analyzer.
[Project 3 soundness theorem](../../src/Project3/Executable/Soundness.v#L44)

## Finite targets for variable jumps

Project 3 already dispatches literal gotos directly. For `goto r`, collect
the signed literals assigned to `r` in one prepass and dispatch each through
the existing label lookup, including ghost labels and `End` for unmatched
values. The absence of `&r` prevents indirect writes to `r`. Preserve the
literal on each edge and filter by equality before contributing to its
destination. If several literals dispatch to `End`, join their filtered
states there. Forward propagation, narrowing, and the invariant checker use
the same edge transfer.
[Jump transfer](../../src/Project3/Executable/Transfer.v#L110) ·
[Dispatch](../../src/Project3/Skeleton/ControlFlow.v#L189)

If joins at shared blocks still mix caller states, partition selected states
by the return variable's literal value. Assignments update the partition key.
Join excess partitions into an unknown-key state that uses the same finite
jump table. Collect candidates from every partition at each original label.
[Shared multiplication block](../../watercheck/examples/no-watermark/12.d)

## New uses of scaled guards

- **Tighten the existing backward rule.** Project 3 already inverts singleton
  multiplication, including negative coefficients. Exact integers remove the
  wraparound check. For positive `c`, map a projected interval `[l,u]` to
  `[ceil(l/c), floor(u/c)]`. The existing code floors both endpoints. The
  exit of `2*x < 5` therefore tightens from `x >= 2` to `x >= 3`.
  Reflect the interval for negative `c`. For zero, test the comparison with
  zero and retain the integer requirement on `x`.
  [Existing interval inversion](../../src/Project3/Executable/Backward.v#L8)
- **Derive widening thresholds in the counter's units.** For constant RHSs,
  add the projected bounds to the fixed threshold set for that loop. A guard
  of `2*x < 1000` contributes 499 and 500.
  [Project 3 thresholds](../../src/Project3/Executable/Solver.v#L57)
- **Summarize selected fixed-step loops.** For a single-entry post-tested loop
  with a stable threshold `T`, a body of constant translations, and a net
  step `d > 0` for `x < T`, the first exit is at `x0 + n*d` where
  `n = max(1, ceil((T-x0)/d))`. Use the shared iteration count to derive
  states at every original body label and ghost test, including the first
  iteration. Prove RHS stability over actual CFG paths and read locations.
  A fresh input, a pointee changed through an alias, or a write reached by
  goto can invalidate reuse of an RHS value. In those cases use the
  per-test transfer. [Repeat compilation](../../src/Project3/Skeleton/ControlFlow.v#L39)

## Performance changes to measure separately

| Project 3 baseline | Proposed change |
| --- | --- |
| The solver determines cyclic residue growth from dependency ancestry. [Worklist](../../src/Project3/Executable/Solver.v#L38) | Evaluate strongly connected component scheduling on the finite CFG, including goto cycles. Use the same ancestry policy in both scheduling variants to measure propagation and history-update costs separately. |
| P2 checks each pair once, while the relation map stores both orders and self-pairs. [Pair initialization](../../src/Project3/Executable/Memory.v#L73) · [P2 scan](../../src/Project3/Executable/Watermarks.v#L22) | Intern variable IDs and keep one sum and one oriented difference per distinct pair. Derive the reverse difference and self-pairs on demand. With 49 variables this uses 1,176 slots, down from 2,401. Preserve the bottom fact for cells that cannot coexist as integers. |
| Assignment recomputes only affected descriptors after visiting the entire map. [Assignment transfer](../../src/Project3/Executable/Transfer.v#L48) | Enumerate only canonical pairs involving the assigned variable. With 49 variables this visits at most 48 pair entries. |
| P2 checks the stored sum, then uses generic capped addition to test residues. [P2 test](../../src/Project3/Executable/Watermarks.v#L16) · [Capped addition](../../src/Project3/Executable/Scalar.v#L97) | After the stored-sum check, test for a residue `r` with a matching `(123-r) mod m` in the other operand, for each modulus `m`. Indexed membership avoids materializing sums and can reject even when the current addition cap discards the residue information. |

## Verification and rollout

1. Prove exact-integer transfer soundness and the finite-target jump lemma,
   then extract through the starter signatures for `Analyzer.analysis` and
   `Analyzer.watermarks`. Test large intermediate values, both input bounds,
   and variable jumps to normal labels, ghost labels, and `End`.
2. Tighten guard inversion and add counter thresholds. Test both branches
   with positive, negative, and zero coefficients. For any loop summary,
   check that the result includes all candidates observed by an exact-integer
   oracle on bounded runs. Include a watermark inside a loop with a clean exit.
3. Measure solver scheduling and pair changes individually in the OCaml 5.3.0
   release build with the grader's replacement files. Record runtime, peak
   memory, worklist updates, and full candidate lists. The Project 3 timeout
   case has 485 literal jumps and 1,018 repeat tests. Use it to measure solver
   and loop improvements. Use a shared-return case to measure variable-jump
   pruning and partitioning. [Project 3 results](../project3/result.md)
