# Project 4 benchmark results

Of 35 course cases, **29 met the Project 4 input conditions**. The
comparison covers the **28 cases** both analyzers completed. Across them,
false alarms fell from **9,110 to 3,963**. The sum of the reported wall
times fell from **83.72 s to 54.10 s**. These totals include one
successful long retry per version.

## Changes from Project 3

The comparison uses Project 3 commit `1feb97c`, the baseline for the
benchmarks below. [Project 4 plan](project4_plan.md)

### Program model and integer semantics

- The Project 4 assignment limits programs to fewer than 50 variables,
  requires initialization before reads, restricts repeat guards to
  `c * x op e` with no assignments during the loop to variables in `e`, and
  permits literal jumps or jumps through literal-assigned, non-address-taken
  variables. Each `readInt` chooses independently from `[124, 260523]`, as
  in Project 3. [Assignment instructions](../../instruction.md) ·
  [Input semantics](../../src/Project3/Skeleton/Semantics.v#L27)
- Project 3 used signed machine-word wrapping. Project 4 uses mathematical
  integers in the analyzer and in the extracted reference interpreter tests.
  Exact mode makes wrapping the identity and uses an unbounded numeric top.
  Forward and backward arithmetic can preserve precision across machine-word
  boundaries. The core reuses the checked OCaml `int` fast path and exact
  binary fallback from Project 3. The grader's lexer reads source numerals
  with `int_of_string`, so the extended range in `-analyze` applies to
  computed values. [Integer model](../../src/Project3/Skeleton/Syntax.v#L53) ·
  [Abstract arithmetic](../../src/Project3/Executable/Scalar.v#L84) ·
  [Runtime](../../watercheck/verified_core/int_runtime.ml) ·
  [Starter lexer](../../watercheck/lib/lexer.mll#L38)
- Project 3 could translate stored pair sums and differences for
  `x := x + k`, `x := k + x`, and `x := x - k` only when the operand
  interval ruled out wraparound. In exact mode the same translation applies
  even with unbounded operands. It intersects the shifted relations with
  facts from the updated cells. [Pair translation](../../src/Project3/Executable/Transfer.v#L19)
- For other affine assignments, Project 4 normalizes the right-hand side once
  and substitutes it into each affected pair sum and difference. It combines
  coefficients before evaluating the form in the incoming state. When the
  remaining two terms are a scaled sum or difference, it reads that relation
  from the pair map. Other forms can combine individual cell descriptors.
  For example, after `z := 2*x - y + 7`, `z + y` simplifies to `2*x + 7`.
  The existing transfers cover nonlinear expressions, reads through pointers,
  fresh input, and machine-word mode. [Affine forms](../../src/Project3/Executable/Affine.v) ·
  [Assignment transfer](../../src/Project3/Executable/Transfer.v#L51)

### Control flow and repeated guards

- Project 3 dispatched literal jumps directly and considered every point for
  a variable jump. Project 4 builds a table during CFG compilation for each
  variable used as a jump target. The table contains the distinct signed
  literals assigned to that variable. A nonliteral assignment or a general
  jump expression triggers the all-points fallback. Each table entry uses the
  existing dispatch to a normal label, a ghost label, or `End` for an unmatched
  literal. Each finite edge keeps its literal and filters the incoming state
  by equality to that literal. When several literals dispatch to `End`, their
  filtered states join there. General jump expressions still enumerate all
  destinations and send the incoming state to `End`. The solver, narrowing,
  and invariant checker share the edge transfer. [Jump table](../../src/Project3/Skeleton/ControlFlow.v#L77) ·
  [Jump transfer](../../src/Project3/Executable/Transfer.v#L110) ·
  [Narrowing dependencies](../../src/Project3/Executable/NarrowingWorklist.v#L63) ·
  [Invariant checker](../../src/Project3/Executable/Check.v#L16)
- Project 3 already inverted multiplication by a singleton coefficient. For
  `c > 0`, Project 4 rounds the projected lower bound up and the upper bound
  down, changing `[floor(l/c), floor(u/c)]` to
  `[ceil(l/c), floor(u/c)]`. A negative coefficient reflects the interval
  first. For zero, the guard checks branch feasibility and the inverse
  restricts the operand to integers without adding numeric bounds. For
  `2*x < 251`, the exit lower bound rises from 125 to 126.
  [Backward filter](../../src/Project3/Executable/Backward.v#L8)
- Project 3 collected machine bounds, fixed watermark-related thresholds,
  and thresholds from source literals. Project 4 drops the machine bounds
  and also projects both outcomes of test instructions of the form
  `c * x op k` with signed literal `c` and `k`. The finite projected bounds
  go into the solver's global widening threshold set. For `2*x < 1000`,
  these include 499 and 500. [Thresholds](../../src/Project3/Executable/Solver.v#L61)

### Worklists, pair updates, and watermark checks

Both versions detect cyclic residue growth using dependency ancestry. Project 4
updates the growth counter only when a cyclic contribution grows a residue set.
The Project 4 default now delays widening for 20 updates per point. With the
old delay of 10, the new affine facts caused the reduction loop in
`no-watermark/10.d` to widen `r` and `tag` to unbounded intervals. The
20-update delay preserved the finite intervals and eliminated the resulting
1,488 false candidates.
[Solver](../../src/Project3/Executable/Solver.v#L34)

| Change | Project 3 | Project 4 |
| --- | --- | --- |
| Narrowing queue | After a change, appended the dependents and deduplicated the entire pending list. | Checks each newly scheduled successor for membership in the pending list and prepends it if absent. [Narrowing queue](../../src/Project3/Executable/NarrowingWorklist.v#L165) |
| Assignment updates | Visited the full relation map to recompute descriptors involving the assigned variable. | Enumerates incident pair keys from the variable map and updates the stored descriptors for those keys. This visits a linear number of keys per assignment while the map retains both pair orders and self-pairs. [Assignment](../../src/Project3/Executable/Transfer.v#L63) · [Pair initialization](../../src/Project3/Executable/Memory.v#L73) |
| P2 (`x + y = 123`) | Checked the stored sum, then constructed the two operands' possible residue sums using capped addition. | Checks the stored sum and searches directly for complementary residues `r` and `(123-r) mod m` in each of the residue sets for moduli 109 and 2389. This can reject impossible sums even above the old residue-product cap. Membership uses a list scan. [P2 check](../../src/Project3/Executable/Watermarks.v#L16) · [Residue membership](../../src/Common/ResidueSets.v#L23) |

### Soundness, extraction, and verification

- The jump proof establishes that a variable with a finite table can contain
  only its collected literals in a reachable state. It uses the absence of
  `&r` to rule out writes through aliases, and it connects reachability in the
  original exact-integer CFG to the CFG with the table. The table construction
  checks direct assignments. The location theorem assumes `jump_addresses_safe`
  and a `Checked` result. It proves that every reachable P1 witness and P2
  pair occurs in the candidate list at its point. The corresponding absence
  theorem covers an empty `Checked` list. [Jump simulation](../../src/Project3/Executable/Soundness.v#L136) ·
  [Soundness theorems](../../src/Project3/Executable/Soundness.v#L223)
- Extraction adds `analyze4_with` and the OCaml bridge selects it from
  `Analyzer.analysis`. The starter `Analyzer.watermarks` interface projects
  P1 variables and both variables in each P2 pair to label-variable locations.
  The extraction manifest records exact arithmetic for Project 4 and signed
  wrapping for Project 3. The analysis defaults to narrowing only when
  widening leaves a candidate.
  Rocq proof terms and the jump-address hypothesis are erased on extraction.
  The address restriction is a precondition supplied by the assignment.
  [Extraction](../../extraction/ExtractWatercheck.v#L73) ·
  [Manifest](../../scripts/extraction_manifest.py#L43) ·
  [OCaml bridge](../../watercheck/lib/verified_bridge.ml#L43) ·
  [Starter interface](../../watercheck/lib/analyzer.ml#L217)
- New regressions cover affine cancellation and translation of stored pair
  relations, arithmetic beyond the machine maximum, rounded loop
  exits, signed literal jumps to ghost labels, multiple unmatched literals
  that dispatch to `End`, and P2 residue checks
  above the old product cap. The native trace and invariant tests now use the
  exact-integer CFG with jump tables. The Rocq assumption audit and kernel
  check passed. The extracted analyzer passed the native core suite and
  534 integration and differential checks.
  [Rocq regressions](../../src/Project3/Examples/VerifiedExamples.v#L44) ·
  [Assumption audit](../../src/Project3/Examples/Assumptions.v#L51) ·
  [Native tests](../../watercheck/tests/checks.ml) ·
  [Integration tests](../../tests/test_watercheck.py)

### Remaining plan items

- The broader `project4_conditions` predicate is pending. The proof uses the
  narrower jump-address hypothesis, and the validator checks the width, labels,
  and literals. The variable bound, guard shape and RHS stability, and
  initialization before reads are assignment conditions.
  [Validator](../../src/Project3/Skeleton/ControlFlow.v#L202) ·
  [Jump-address hypothesis](../../src/Project3/Executable/Soundness.v#L136)
- Return-value partitioning and fixed-step loop summaries remain open.
  The solver uses a shared threshold set and evaluates
  guards per test. [Assignment and jump transfers](../../src/Project3/Executable/Transfer.v#L49) ·
  [Thresholds](../../src/Project3/Executable/Solver.v#L76)
- Full SCC scheduling, interned variable IDs with canonical pair storage,
  and indexed residue membership remain open. The measurements below cover
  the combined implementation. Per-change profiling and worklist update
  counts remain outstanding.
  The report records output agreement and false-alarm differences for the
  completed cases. Full per-case candidate lists are absent from the report.
  [Performance and verification plan](project4_plan.md#performance-changes-to-measure-separately)

## Benchmark setup and eligibility

The baseline was commit `1feb97c`. Both versions were built with
`dune build --profile release` after replacing the four grader files with
their versions from `cd2bf60`. The completed cases were measured through the
grading executable's `-analyze` entry point, including startup and parsing,
on an Intel Core i9-12900KF with OCaml 5.3.0, Dune 3.24.1, and Menhir 20260209.
Project 4 was re-measured after the jump-filter change. Project 3 timings are
retained from the preceding comparison on the same machine.

The benchmark pools the course examples in both folders. The eligibility
check counts all distinct identifiers, including address operands. It reads
a bare loop counter `x` as `1 * x` and normalizes comparisons such as
`0 < i` to `i > 0` for screening. The analyzer runs on the original
source files. The check also covers loop RHS stability across called blocks,
literal assignments and address use for jump variables, and initialization
before reads. [Course benchmark download](https://ropas.snu.ac.kr/~ta/4541.664A/26/show/testcase-examples-2/) ·
[Project 4 instructions](../../instruction.md)

| Excluded case | Reason |
| --- | --- |
| [no-watermark/16.d](../../watercheck/examples/no-watermark/16.d) | The loop guard uses `d + d` on the left. |
| [no-watermark/18.d](../../watercheck/examples/no-watermark/18.d), [no-watermark/20.d](../../watercheck/examples/no-watermark/20.d), [watermark/14.d](../../watercheck/examples/watermark/14.d) | A loop guard has an offset inside the scaled term, such as `2*(h - 260524)`. |
| [no-watermark/21.d](../../watercheck/examples/no-watermark/21.d) | 403 distinct variables. The assignment requires fewer than 50. |
| [watermark/05.d](../../watercheck/examples/watermark/05.d) | The target `goto k * 4` is an arithmetic expression. |

## Wall time and false alarms

For the completed cases, the initial limit was 30 seconds. Cases completed
within that limit use the median of three runs. `no-watermark/19.d` exceeded
30 seconds and uses one retry per version with a 600-second limit.
The 600-second timeout entries for `watermark/12.d` are from earlier runs.
Its Project 3 run used an Intel Core Ultra 7 155H with OCaml 5.2.0. The
updated Project 4 build also exceeded 30 seconds on this literal-jump case.

An alarm counts once per (program point, predicate candidate) pair if the
predicate has no concrete witness at that point. One P2 pair counts once
even though the CLI prints both variables. For no-watermark programs we use
the course classification. Concrete executions supply the witnesses for
the watermark cases, including the complete trace of the input-free
`watermark/13.d`.

| Case | Variables | P3 wall time (s) | P4 wall time (s) | P3 false alarms | P4 false alarms |
| --- | ---: | ---: | ---: | ---: | ---: |
| [no-watermark/01.d](../../watercheck/examples/no-watermark/01.d) | 1 | 0.0128 | 0.0041 | 0 | 0 |
| [no-watermark/02.d](../../watercheck/examples/no-watermark/02.d) | 4 | 0.0063 | 0.0045 | 0 | 0 |
| [no-watermark/03.d](../../watercheck/examples/no-watermark/03.d) | 1 | 0.0096 | 0.0041 | 0 | 0 |
| [no-watermark/04.d](../../watercheck/examples/no-watermark/04.d) | 2 | 0.0040 | 0.0043 | 0 | 0 |
| [no-watermark/05.d](../../watercheck/examples/no-watermark/05.d) | 4 | 0.0103 | 0.0059 | 0 | 0 |
| [no-watermark/06.d](../../watercheck/examples/no-watermark/06.d) | 4 | 0.0048 | 0.0041 | 0 | 0 |
| [no-watermark/07.d](../../watercheck/examples/no-watermark/07.d) | 2 | 0.0142 | 0.0101 | 0 | 0 |
| [no-watermark/08.d](../../watercheck/examples/no-watermark/08.d) | 3 | 0.0085 | 0.0070 | 0 | 0 |
| [no-watermark/09.d](../../watercheck/examples/no-watermark/09.d) | 20 | 0.4882 | 0.1847 | 0 | 0 |
| [no-watermark/10.d](../../watercheck/examples/no-watermark/10.d) | 22 | 2.1782 | 3.6224 | 0 | 0 |
| [no-watermark/11.d](../../watercheck/examples/no-watermark/11.d) | 2 | 0.0254 | 0.0197 | 0 | 0 |
| [no-watermark/12.d](../../watercheck/examples/no-watermark/12.d) | 27 | 4.9477 | 4.1449 | 0 | 0 |
| [no-watermark/13.d](../../watercheck/examples/no-watermark/13.d) | 2 | 0.0097 | 0.0069 | 16 | 0 |
| [no-watermark/14.d](../../watercheck/examples/no-watermark/14.d) | 2 | 0.0107 | 0.0056 | 14 | 0 |
| [no-watermark/15.d](../../watercheck/examples/no-watermark/15.d) | 4 | 0.1505 | 0.3444 | 95 | 0 |
| [no-watermark/17.d](../../watercheck/examples/no-watermark/17.d) | 27 | 4.8440 | 4.1501 | 0 | 0 |
| [no-watermark/19.d](../../watercheck/examples/no-watermark/19.d) | 46 | 68.2453 (retry) | 38.8337 (retry) | 6,492 | 2,232 |
| [watermark/01.d](../../watercheck/examples/watermark/01.d) | 3 | 0.0057 | 0.0043 | 0 | 0 |
| [watermark/02.d](../../watercheck/examples/watermark/02.d) | 3 | 0.0033 | 0.0053 | 0 | 0 |
| [watermark/03.d](../../watercheck/examples/watermark/03.d) | 3 | 0.0047 | 0.0160 | 0 | 0 |
| [watermark/04.d](../../watercheck/examples/watermark/04.d) | 2 | 0.0047 | 0.0150 | 0 | 0 |
| [watermark/06.d](../../watercheck/examples/watermark/06.d) | 4 | 0.0059 | 0.0183 | 0 | 0 |
| [watermark/07.d](../../watercheck/examples/watermark/07.d) | 3 | 0.0047 | 0.0165 | 0 | 0 |
| [watermark/08.d](../../watercheck/examples/watermark/08.d) | 2 | 0.0084 | 0.0226 | 5 | 0 |
| [watermark/09.d](../../watercheck/examples/watermark/09.d) | 2 | 0.0122 | 0.0129 | 0 | 0 |
| [watermark/10.d](../../watercheck/examples/watermark/10.d) | 20 | 0.4729 | 0.2078 | 12 | 0 |
| [watermark/11.d](../../watercheck/examples/watermark/11.d) | 2 | 0.0300 | 0.0297 | 0 | 0 |
| [watermark/12.d](../../watercheck/examples/watermark/12.d) | 21 | 600 s timeout | 600 s timeout | — | — |
| [watermark/13.d](../../watercheck/examples/watermark/13.d) | 20 | 2.1934 | 2.3978 | 2,476 | 1,731 |
| **Total for 28 completed cases** | | **83.7161** | **54.1026** | **9,110** | **3,963** |

Across the 27 cases completed within 30 seconds, the sum of per-case
medians fell from 15.47 to 15.27 seconds. On the longer
`no-watermark/19.d` retry, Project 4 finished 29.41 seconds sooner and
used 553 MiB peak RSS compared with 744 MiB for Project 3.
The earlier 600-second runs of `watermark/12.d` produced no candidate line.
Peak RSS in those runs was 8.99 GiB for Project 4 and 6.38 GiB for Project 3.

### False-alarm details

- In `no-watermark/13.d`, affine substitution establishes `i+j=100` after
  `j := 100-i`. The loop updates shift that sum between 100 and 101. The
  guard transfers use the sum to keep `j` within `[-249900,-24]`, which
  excludes the nearest negative P1 value, `-260278`. All 16 Project 3
  candidates disappear. [Case 13](../../watercheck/examples/no-watermark/13.d)
- In `no-watermark/14.d`, `j := i+2` establishes `j-i=2` and an even
  sum. The two updates preserve the parity, and the loop exit gives
  `i` in `[100,101]` and `j` in `[102,103]`. All 14 Project 3
  candidates disappear. [Case 14](../../watercheck/examples/no-watermark/14.d)
- In `no-watermark/15.d`, the inner loop doubles the offset of `x`
  from 124. Its values follow `124 + 2^k`, and `y` differs from the
  preceding `x` by 260401. Project 3 reported 31 false P1 and 64 false P2
  candidates. Project 4 returned an empty line.
  [Case 15](../../watercheck/examples/no-watermark/15.d)
- In `no-watermark/19.d`, false P1 candidates fell from 163 to 162 and
  false P2 candidates fell from 6,329 to 2,070. All 2,232 Project 4
  candidates were also present in Project 3. Affine substitution removes
  seven additional P2 candidates by establishing that `r + tag` is a
  multiple of 2105 after `r := tag * 2104`. [Case 19](../../watercheck/examples/no-watermark/19.d)
- In `watermark/08.d`, Project 3 reported five false `i + x = 123`
  candidates at labels 6, 7, 8, 9, and `end`. Its single execution has
  `i + x > 123` both when `i > 0` and when `i = 0`. Project 4
  removed these five candidates and kept all eight genuine P1 candidates
  for `x`. [Case 08](../../watercheck/examples/watermark/08.d)
- In `watermark/10.d`, setting all ten inputs to 127 witnesses the 144
  genuine P2 candidates before `end`. Project 3 also reported 12 false
  `ret + v = 123` candidates at `end`. Project 4 filters the shared
  `goto ret` edge to `End` by `ret = 0`. The incoming return addresses are
  in `[97,140]`, so the edge contributes no state. The final assignment
  `ret := 0` supplies the reachable `end` state and all 12 false candidates
  disappear.
  [Case 10](../../watercheck/examples/watermark/10.d) ·
  [`End` transfer](../../src/Project3/Executable/Transfer.v#L110)
- In `watermark/13.d`, both analyzers retained all four genuine P1
  candidates for `tag`, at labels 75, ghost 76, 77, and `end`.
  Project 4 reported 745 fewer false candidates. Exact arithmetic removed
  715 P2 candidates involving `tag`, and affine substitution removed 30
  more because `a + adler = 65536*b + 2*a` is even after the checksum
  assignment. [Case 13](../../watercheck/examples/watermark/13.d)

### Earlier Project 3 alarms

Reproducing commit `b85d88b` gave the false alarms documented before the
pair-translation change. The final Project 3 baseline and Project 4 both
excluded these alarms.

| Case | Earlier false alarms |
| --- | --- |
| [`no-watermark/11.d`](../../watercheck/examples/no-watermark/11.d) | P1 for `j` and P2 for `i + j` at each of labels 7 through 13, 14 false predicate candidates. |
| [`examples/3.d`](../../watercheck/examples/3.d) | P2 for `x + y` at labels 6 through 9 and `end`, five false predicate candidates. The five P1 candidates for `y` are genuine. |

[`Project 3 result`](../project3/result.md#effect-of-preserving-pair-relations)

## Targeted checks

- A program starting with `r:=999999; goto r;` followed by 5,000 `x:=7`
  assignments took a median of 0.513 s in Project 3 and 0.035 s in Project 4. Both
  versions returned an empty line. The variable jump reaches `End` directly
  in Project 4.
- In `x:=124; repeat x:=x+1 while 2*x < 251; y:=x-2`, the loop exits with
  `x=126` and `y=124`. Project 3 reported `(end, y)`. Project 4 returned an
  empty line.
