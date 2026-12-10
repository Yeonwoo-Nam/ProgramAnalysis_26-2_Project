# Project 4 benchmark results

Of 35 course cases, **29 met the Project 4 input conditions** and both
analyzers completed **28** within 600 seconds. Across those 28 cases,
false alarms fell from **9,110 to 4,041**. The sum of the reported wall
times fell from **112.64 s to 65.60 s**. These totals include one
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

### Control flow and repeated guards

- Project 3 dispatched literal jumps directly and considered every point for
  a variable jump. Project 4 builds a table during CFG compilation for each
  variable used as a jump target. The table contains the distinct signed
  literals assigned to that variable. A nonliteral assignment or a general
  jump expression triggers the all-points fallback. Each table entry uses the
  existing dispatch to a normal label, a ghost label, or `End` for an unmatched
  literal. Named destinations filter the incoming state by equality to their
  label. `End` receives the incoming state unfiltered, even when the unmatched
  literal is absent from that state. The solver, narrowing, and invariant checker
  share these destination and transfer rules. [Jump table](../../src/Project3/Skeleton/ControlFlow.v#L77) ·
  [Jump transfer](../../src/Project3/Executable/Transfer.v#L93) ·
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
- New regressions cover arithmetic beyond the machine maximum, rounded loop
  exits, signed literal jumps to ghost labels and `End`, and P2 residue checks
  above the old product cap. The native trace and invariant tests now use the
  exact-integer CFG with jump tables. The Rocq assumption audit and kernel
  check passed. The ancestry-tracking build passed the native core suite and
  531 integration and differential checks.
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
- General affine pair substitution for `x := ±y + k`, per-literal filtering
  of `End` contributions, return-value partitioning, and fixed-step loop
  summaries remain open. The solver uses a shared threshold set and evaluates
  guards per test. [Assignment and jump transfers](../../src/Project3/Executable/Transfer.v#L49) ·
  [Thresholds](../../src/Project3/Executable/Solver.v#L76)
- Full SCC scheduling, interned variable IDs with canonical pair storage,
  and indexed residue membership remain open. The measurements below cover
  the combined implementation. The planned per-change profiling, worklist
  update counts, and release measurements under OCaml 5.3.0 remain outstanding.
  The report records output agreement and false-alarm differences for the
  completed cases. Full per-case candidate lists are absent from the report.
  [Performance and verification plan](project4_plan.md#performance-changes-to-measure-separately)

## Benchmark setup and eligibility

The baseline was commit `1feb97c`. Both versions were built with
`dune build --profile release` after replacing the four grader files with
their versions from `cd2bf60`. Timings include process startup and parsing
and use the grading executable's `-analyze` entry point. The machine had an
Intel Core Ultra 7 155H, OCaml 5.2.0, Dune 3.21.0, and Menhir 20260122.
The required OCaml 5.3.0 compiler was unavailable in the benchmark workspace.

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

Each case had a 30-second initial limit. The times for cases completed
within that limit are medians of three runs. Project 4's timings were
refreshed with ancestry tracking and the Project 3 baseline uses the
previously recorded timings. Cases that timed out had a 600-second retry.
The values for `no-watermark/19.d` come from a single retry per version.

An alarm counts once per (program point, predicate candidate) pair if the
predicate has no concrete witness at that point. One P2 pair counts once
even though the CLI prints both variables. For no-watermark programs we use
the course classification. Concrete executions supply the witnesses for
the watermark cases, including the complete trace of the input-free
`watermark/13.d`.

| Case | Variables | P3 wall time (s) | P4 wall time (s) | P3 false alarms | P4 false alarms |
| --- | ---: | ---: | ---: | ---: | ---: |
| [no-watermark/01.d](../../watercheck/examples/no-watermark/01.d) | 1 | 0.0023 | 0.003 | 0 | 0 |
| [no-watermark/02.d](../../watercheck/examples/no-watermark/02.d) | 4 | 0.0027 | 0.003 | 0 | 0 |
| [no-watermark/03.d](../../watercheck/examples/no-watermark/03.d) | 1 | 0.0022 | 0.002 | 0 | 0 |
| [no-watermark/04.d](../../watercheck/examples/no-watermark/04.d) | 2 | 0.0021 | 0.003 | 0 | 0 |
| [no-watermark/05.d](../../watercheck/examples/no-watermark/05.d) | 4 | 0.0045 | 0.004 | 0 | 0 |
| [no-watermark/06.d](../../watercheck/examples/no-watermark/06.d) | 4 | 0.0022 | 0.003 | 0 | 0 |
| [no-watermark/07.d](../../watercheck/examples/no-watermark/07.d) | 2 | 0.0099 | 0.009 | 0 | 0 |
| [no-watermark/08.d](../../watercheck/examples/no-watermark/08.d) | 3 | 0.0052 | 0.004 | 0 | 0 |
| [no-watermark/09.d](../../watercheck/examples/no-watermark/09.d) | 20 | 0.8000 | 0.265 | 0 | 0 |
| [no-watermark/10.d](../../watercheck/examples/no-watermark/10.d) | 22 | 3.0137 | 2.892 | 0 | 0 |
| [no-watermark/11.d](../../watercheck/examples/no-watermark/11.d) | 2 | 0.0274 | 0.022 | 0 | 0 |
| [no-watermark/12.d](../../watercheck/examples/no-watermark/12.d) | 27 | 7.4352 | 5.710 | 0 | 0 |
| [no-watermark/13.d](../../watercheck/examples/no-watermark/13.d) | 2 | 0.008 | 0.004 | 16 | 15 |
| [no-watermark/14.d](../../watercheck/examples/no-watermark/14.d) | 2 | 0.010 | 0.006 | 14 | 14 |
| [no-watermark/15.d](../../watercheck/examples/no-watermark/15.d) | 4 | 0.161 | 0.131 | 95 | 0 |
| [no-watermark/17.d](../../watercheck/examples/no-watermark/17.d) | 27 | 6.031 | 5.753 | 0 | 0 |
| [no-watermark/19.d](../../watercheck/examples/no-watermark/19.d) | 46 | 91.300 (retry) | 47.580 (retry) | 6,492 | 2,239 |
| [watermark/01.d](../../watercheck/examples/watermark/01.d) | 3 | 0.0040 | 0.003 | 0 | 0 |
| [watermark/02.d](../../watercheck/examples/watermark/02.d) | 3 | 0.0026 | 0.003 | 0 | 0 |
| [watermark/03.d](../../watercheck/examples/watermark/03.d) | 3 | 0.0032 | 0.003 | 0 | 0 |
| [watermark/04.d](../../watercheck/examples/watermark/04.d) | 2 | 0.0038 | 0.002 | 0 | 0 |
| [watermark/06.d](../../watercheck/examples/watermark/06.d) | 4 | 0.0051 | 0.003 | 0 | 0 |
| [watermark/07.d](../../watercheck/examples/watermark/07.d) | 3 | 0.0034 | 0.003 | 0 | 0 |
| [watermark/08.d](../../watercheck/examples/watermark/08.d) | 2 | 0.0093 | 0.005 | 5 | 0 |
| [watermark/09.d](../../watercheck/examples/watermark/09.d) | 2 | 0.0158 | 0.012 | 0 | 0 |
| [watermark/10.d](../../watercheck/examples/watermark/10.d) | 20 | 0.8215 | 0.293 | 12 | 12 |
| [watermark/11.d](../../watercheck/examples/watermark/11.d) | 2 | 0.0441 | 0.035 | 0 | 0 |
| [watermark/12.d](../../watercheck/examples/watermark/12.d) | 21 | 600 s timeout | 600 s timeout | — | — |
| [watermark/13.d](../../watercheck/examples/watermark/13.d) | 20 | 2.905 | 2.842 | 2,476 | 1,761 |
| **Total for 28 completed cases** | | **112.6352** | **65.598** | **9,110** | **4,041** |

Across the 27 cases that completed within 30 seconds, the sum of per-case
medians fell from 21.3352 to 18.018 seconds (**15.5%**). On the longer
`no-watermark/19.d` retry, Project 4 finished 43.720 seconds sooner and
used 612 MiB peak RSS compared with 745 MiB for Project 3.
`watermark/12.d` reached the 600-second limit on both versions without
a candidate line. Its peak RSS was 6.38 GiB for Project 3 and 5.37 GiB in
the Project 4 ancestry-policy run. The final release build also reached the
30-second limit on this case.

### False-alarm details

- In `no-watermark/15.d`, the inner loop doubles the offset of `x`
  from 124. Its values follow `124 + 2^k`, and `y` differs from the
  preceding `x` by 260401. Project 3 reported 31 false P1 and 64 false P2
  candidates. Project 4 returned an empty line.
  [Case 15](../../watercheck/examples/no-watermark/15.d)
- In `no-watermark/19.d`, false P1 candidates fell from 163 to 162 and
  false P2 candidates fell from 6,329 to 2,077. All 2,239 Project 4
  candidates were also present in Project 3. [Case 19](../../watercheck/examples/no-watermark/19.d)
- In `watermark/08.d`, Project 3 reported five false `i + x = 123`
  candidates at labels 6, 7, 8, 9, and `end`. Its single execution has
  `i + x > 123` both when `i > 0` and when `i = 0`. Project 4
  removed these five candidates and kept all eight genuine P1 candidates
  for `x`. [Case 08](../../watercheck/examples/watermark/08.d)
- In `watermark/10.d`, setting all ten inputs to 127 witnesses the 144
  genuine P2 candidates before `end`. Both analyzers reported 12 false
  `ret + v = 123` candidates at `end` for
  `v` in `{a0,a1,a2,a3,a4,b0,b1,b2,b3,b4,x,y}`. Concrete execution
  reaches `end` with `ret = 0` and the other reported variables in
  `[0,3]`. Both analyzers can propagate `ret = 120` to `end`
  because the jump transfer leaves that contribution unfiltered.
  [Case 10](../../watercheck/examples/watermark/10.d) ·
  [`End` transfer](../../src/Project3/Executable/Transfer.v#L93)
- In `watermark/13.d`, both analyzers retained all four genuine P1
  candidates for `tag`, at labels 75, ghost 76, 77, and `end`.
  Project 4 reported 715 fewer false candidates and completed in a
  median of 2.842 seconds. [Case 13](../../watercheck/examples/watermark/13.d)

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
  assignments took a median of 0.555 s in Project 3 and 0.039 s in Project 4. Both
  versions returned an empty line. The variable jump reaches `End` directly
  in Project 4.
- In `x:=124; repeat x:=x+1 while 2*x < 251; y:=x-2`, the loop exits with
  `x=126` and `y=124`. Project 3 reported `(end, y)`. Project 4 returned an
  empty line.
