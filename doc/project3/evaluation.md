# Project 3 implementation and evaluation

Validated on 2026-12-03 with Rocq 9.0.1 / Standard Library 9.0.0,
OCaml 5.3.0, Dune 3.24.1, Menhir 20260209, and Zarith 1.14.
The four programs in `watercheck/examples/` are the available supplied suite.
No additional TA suite was available for this evaluation.

## Implemented analyzer

The production path is `-analyze` → `Verified_bridge.analyze` → extracted
`Soundness.analyze`. All abstract interpretation decisions are Gallina code:
AST validation, CFG construction, numeric operations, tagged cells and pointers,
conditional sum/difference relations, filters, queued iteration, widening,
independent invariant checking, stabilizing interval/residue narrowing, and candidate enumeration.
The handwritten OCaml bridge only converts data and presents results.

### Rocq source and extraction boundary

The analyzer reuses arithmetic originally developed for Project 2. That code
now lives in `src/Common/`: constructive residue operations, scalar descriptors,
interval/congruence arithmetic, classification, and their proofs. It has no
dependency on either project's language or analysis. Project 1/2 specifications,
classical predicate abstraction, generic CPO/analysis framework, and old examples
live in `src/Project12/`. The new language model, analyzer, proofs, and regression
examples live in `src/Project3/`.

Before this separation, `Executable/Scalar.v` imported the old
`Watermark/OperatorProperty.v`, transitively loading old operators, memory
specifications, language semantics, and generic analysis proofs. The new
`src/Project3/Executable/Scalar.v` imports `Common/ScalarCase.v` instead.
Project 3 now has **no import dependency on `src/Project12/`**. The old projects
reuse the same shared arithmetic rather than keeping a second copy.

`make watercheck-extract` builds only Common and Project 3 core theories.
`src/Project3/Examples/` contains proof regressions/audit commands and is not an
extraction root. The concrete interpreter is deliberately included as a test
oracle root; the production analyzer does not invoke it. Rocq erases proof terms
and emits the computational closure of the selected roots, not every definition
in every imported file.

`python3 scripts/rocq_dependencies.py --check` checks the actual `coqdep` file
closure and rejects a Project12 dependency. The manifest records the extraction
closure separately from regression sources; it no longer hashes all old Rocq
files as if they were analyzer dependencies. `make audit-project3` checks only
Project 3 and shared dependencies; `make audit-project12` preserves the old audit,
and `make audit` runs both. The source package excludes `src/Project12/`; its
isolation check rebuilds the Project 3 proofs and regenerates identical OCaml
with the old source tree absent.

The source split originally preserved the generated implementation byte for
byte. The solver has since been changed to terminate by a proved stabilization
rank, replacing its fuel argument. The current generated-source hashes and
source closure are recorded in `watercheck/verified_core/provenance.json`.
The performance results below are regenerated for the current implementation.

Project 3 definition/proof files are organized into a `Definitions` part followed
by a `Lemmas and theorems` part, preserving declaration names and the relative
order of executable definitions. Transparent decidable equality and termination
obligations remain attached to executable definitions. Proof-carrying iteration
is declared after its domain preservation and progress lemmas.
`Examples/Assumptions.v` contains only audit commands. The regrouped sources are
kernel-checked again, with extraction provenance regenerated for the current sources.

The skeleton-compatible semantics use initially empty partial memory,
integer/location tags, primitive comparisons that evaluate each operand once,
left-to-right independent reads, repeat bodies before their first condition,
normal and ghost label dispatch, and termination on an invalid integer target.
Source arithmetic wraps at the OCaml signed payload width (`Sys.int_size`, 63
here). Abstract calculations and P2 sums use mathematical integers via Zarith.
The formal entry point validates widths 31 or 63, labels, and literals.
Each read independently accepts integers in `[124, 260523]` inclusive. The
abstract value keeps that interval and uses top for congruence and both residue
sets. The concrete interpreter and extracted oracle both reject out-of-range
reads.

P1 means an initialized integer is congruent to 123 modulo 260401.
P2 means two distinct initialized integer variables have mathematical sum 123.
Every reachable prefix is included, including the initial and final states and
states before a later fault. The analyzer makes no fault-freedom or termination
claim. `ABSENT` excludes both properties, `MAYBE` retains candidates without
claiming witnesses, and `UNKNOWN` never represents successful absence.

The implementation retains interval/congruence and two residue components
(109 and 2389), plus finite location sets and undefined-value flags. Relations
apply only when both cells contain integers. F1–F4 filtering includes constant
and pair comparisons, nonzero guards, interval/congruence alignment, bounded
residue reduction, safe backward addition/subtraction/negation/scaling, and
separate dereference alias branches. Guard inversion skips arithmetic for which
the abstract no-overflow check fails. A final inclusion check protects filter
reductiveness. Optional interval/residue narrowing runs to stabilization without a round
budget. Its direct reachable-state coverage proof does not require a runtime
invariant acceptance test.

### Soundness-preserving tuning controls

Four analysis controls are exposed at runtime; three further tuning choices are
currently defined in Gallina source. These controls trade precision and
computation cost while preserving soundness. Coarser settings can produce more
`MAYBE` results while keeping reported absence sound.

| Control | Current default | Access | Effect and soundness conditions |
| --- | --- | --- | --- |
| Widening delay | `3` | CLI: `-widen-delay N` | Allows N updates per point before interval/product widening. Residue acceleration also waits for this phase. Any finite, nonnegative N is sound. |
| Narrowing | On | CLI: `-no-narrow` disables it; `-narrow` enables it | Runs interval and residue narrowing to stabilization, potentially recovering precision at additional cost. Residue intersections do not apply the widening ceiling. Reachable-state coverage is proved in either mode. |
| Residue widening limit | `32` distinct residues per modulus | CLI: `-residue-limit N` | Caps a growing component only on detected dependency cycles. Acyclic finite unions and stable components are preserved. Any nonnegative limit is sound; ceilings above 2389 have the same size effect as 2389. |
| Cyclic residue growth delay | `2` | CLI: `-residue-delay N` | After N prior residue-growing cyclic updates at a destination, further growth widens to `RAll` when widening is active, even below the size ceiling. Any finite, nonnegative N is sound. |
| Residue arithmetic product cap | `4096` input pairs | Source: `Scalar.capped_operation` | When the estimated residue Cartesian product exceeds the cap, return `RAll` for that component. Any nonnegative cap is sound; changing it trades enumeration work against precision. |
| Finite reduction span | `256` | Source: `Scalar.project_finite` | Enumerates intervals satisfying `u-l <= 256`, including at most 257 integer values, to refine residues. Any nonnegative span is sound; smaller spans skip more reductions, while larger spans allow enumeration over wider intervals. |
| Interval widening thresholds | Word bounds, `0`, `122`, `123`, `124`, and source literals with their neighbors | Source: `Solver.thresholds` | Any finite threshold list preserves soundness and stabilization. More thresholds permit more intermediate widening stages; an empty list gives widening directly to infinite endpoints when bounds expand. |

The two remaining numeric source constants and residue operations are in
[`Scalar.v`](../../src/Project3/Executable/Scalar.v); interval threshold generation
is in [`Solver.v`](../../src/Project3/Executable/Solver.v). Changing a source
setting requires rechecking the Rocq proofs and regenerating extraction; it is
not currently a CLI option. Update threshold-specific regressions and benchmark
metadata when changing their defaults.

`-stats` controls reporting only. Source word width and the watermark definitions
specify the semantics and property being analyzed, so they are not performance
tuning controls. The CLI obtains word width from `Sys.int_size`. There is no
production analysis fuel or narrowing-round limit; the concrete test oracle's
execution budget is separate.

## Supplied programs

Commands use `watercheck/_build/default/bin/main.exe -analyze -stats FILE`.

| Program | Checked result | Candidates | Explanation |
| --- | --- | ---: | --- |
| `examples/1.d` | ABSENT | 0 | Residue/interval and relational constraints exclude P1 and P2 throughout execution. |
| `examples/2.d` | ABSENT | 0 | Joined numeric values and pair constraints still exclude both properties. |
| `examples/3.d` | MAYBE | 10 | Five P1 candidates for `y` and five P2 false positives for `x,y`. |
| `examples/4.d` | MAYBE | 4 | P1 for `xp` at L24, L26, G27, END. The concrete final value is 260524 = 260401 + 123. |

In example 3 the loop executes six times. At END, `x=-1` and `y=input+6`.
Input `260518` gives final `y=260524`, a P1 witness. Throughout execution,
whenever both variables are initialized, `x+y` is either `input+5` or `input+4`.
The smallest such sum is 128, which excludes P2 on concrete executions.
Both properties are reported as candidates at L6, L7, L8, G9, and END.
Example 4 reaches the watermark through the aliased store `*i := *i + 260000`.

## Proof and test evidence

The public declarations are
[`analyze_checked_sound`, `analyze_absence_sound`](../../src/Project3/Executable/Soundness.v).
For every `Checked` result, the invariant covers every formally reachable
memory; an empty candidate list therefore excludes both P1 and P2.
[`check_invariant_sound`](../../src/Project3/Executable/Check.v) checks initial coverage
and all successor obligations by independently enumerating the CFG, including
End. It does not trust a list of processed solver edges.

The new public theorems, local transfer/filter results, narrowing soundness and
reductiveness, and the concrete oracle's reachability connection print
`Closed under the global context`. `coqchk` checks each group separately through
`make audit-project3` and `make audit-project12`; `make audit` runs both. The
Project 1/2 specification's classical choice
assumptions remain visible in the old abstraction theorems; the extracted core's
public soundness theorems do not depend on them. Specification-only abstraction
lives in Project12, outside the shared executable residue modules, to prevent
extraction from emitting an informative choice axiom.

[`VerifiedExamples.v`](../../src/Project3/Examples/VerifiedExamples.v) contains kernel-checked
computations for end-to-end absence, positive candidates, width rejection,
an incomplete certificate, overflow, independent reads, and repeat behavior.
No `Admitted` or new axiom was introduced.

### Stabilization without analysis fuel

The supplied skeleton has no fuel requirement. The production `analyze` and
`solve` functions therefore have no fuel parameter, and the CLI has no `-fuel`
option. The concrete execution oracle retains a separate execution budget,
since a source program may diverge.

[`Stabilization.v`](../../src/Project3/Executable/Stabilization.v) defines a binary
lexicographic rank for the finite product of abstract descriptors. It tracks
unreachable states, empty/singleton phases, interval thresholds, congruence
moduli, missing residues, undefined flags, and missing pointer targets.
[`WideningLaws.v`](../../src/Project3/Executable/WideningLaws.v) proves progress
of the actual threshold/product widening: `state_widen_decreases` and
`widening_stabilizes` require no runtime rank test or solver fallback.
Residue widening is selected dynamically for each contribution. The worklist
records causal ancestors of changed source states and detects a cycle when the
destination occurs in the source's dependency history (including self edges).
Only residue-growing cyclic contributions increment the destination's growth
counter. This recognizes cycles through ordinary control flow and `goto`. Histories are
persistent point-key sets. A cheap scan disables tracking when every direct CFG
edge increases its label and there is no `goto`, avoiding history maintenance on
ordinary straight-line paths. For programs containing a `goto`, tracking remains
active; an acyclic jump alone does not constitute dynamic cycle evidence.

Outside detected cycles, residue widening is ordinary canonical union, with no
size cutoff. On cyclic contributions, `-residue-limit` supplies the size ceiling.
After `-residue-delay` previous residue-growing cyclic updates, the effective
ceiling becomes zero. The operator applies a ceiling only to components that
actually grow; stable components retain their precision. Interval/product
widening still starts after `-widen-delay` total updates at the point. These
settings therefore control both when acceleration starts and how much repeated
residue growth it tolerates.

`widen_residue_set_sound` proves coverage for uncapped and capped choices.
`residue_widen_progress` and `state_widen_decreases` hold for every selected
ceiling, including no ceiling. The solver's rank proof therefore allows its
policy to change at each update. Soundness and stabilization do not depend on
the accuracy of the cycle heuristic: the metadata affects precision and cost,
while both operator choices are proved safe. Narrowing remains enabled by default.
`DomainLaws.v` and `DomainClosure.v` establish the representation/order laws
and preservation hypotheses used by those proofs.

The solver sums ranks over its finite point universe, with remaining widening
delays as the first coordinate and queue length as the final coordinate.
Updates decrease the point rank; pops without updates shorten the queue.
`work_order_wf` justifies recursion and `solve_stabilizes` proves queue exhaustion.
`SolverCorrect.solve_correct` proves the returned invariant satisfies
`check_invariant`: a queued point may have outstanding outgoing obligations;
a point outside the queue has all its contributions covered. Source changes
requeue that point, and growing destination states preserve established checks.
The extracted analyzer therefore returns `Checked` unconditionally for valid
inputs. `analyze_valid_total` and `analyze_unknown_iff_invalid` prove that no
valid input can return `Unknown`. There is no `InvariantRejected` constructor.

### Narrowing to stabilization

Narrowing is enabled by default. `-no-narrow` disables `NarrowingWorklist.narrow`, and
`-narrow` explicitly enables it; neither takes a numeric round argument. Standard
interval narrowing fills infinite endpoints from incoming contributions and
keeps finite endpoints fixed; normalization may produce bottom. The operator
also narrows interval coordinates in the sum/difference descriptors. Each residue
component independently takes the exact semantic intersection with its incoming
set: `RAll` can become finite, and finite sets can shrink. When `RAll` becomes
finite, duplicate and out-of-range entries are removed. The widening ceiling
does not apply during descent, so narrowing can recover more than 32 residues.
Congruence, location and undefinedness components remain fixed. Points with no
incoming abstract state disappear. `narrow_residue_set_spec` proves the exact
intersection law; the combined operator satisfies the semantic sandwich law
and is reductive in the executable inclusion order.

Each present point contributes one unit of structural potential; each nonempty
interval contributes one plus its number of infinite endpoints. For residues
modulo M, `RAll` contributes M+1 and a finite set contributes its distinct-entry
count. A strict residue refinement therefore decreases a natural-number
potential: `RAll` becomes a set of at most M elements, or a finite set loses an
element. `residue_narrowing_stabilizes` proves this descent well-founded.
The combined potential is summed over the original finite support.

[`NarrowingWorklist.v`](../../src/Project3/Executable/NarrowingWorklist.v) implements
the production descending worklist. It starts with all stored points, builds a
predecessor index once, and recomputes a point's incoming state from all of its
predecessors. A changed point requeues its static dependents, including
possible computed-goto targets. Conditional and goto predecessors evaluate only
the filters that contribute to the requested target. Pending keys are deduplicated.
Stable points keep their original memory, and aligned cell/pair maps detect changes without
rebuilding the entire invariant or running a global inclusion check.
`narrow_state_idempotent` proves that reusing the same incoming state cannot
refine a point again, so it needs revisiting only when a dependency changes.

`narrowing_order_wf` proves a lexicographic order combining structural potential
and queue length well-founded. A changed point strictly decreases the potential;
a stable pop shortens the queue. `narrow_work_loop_empty` proves queue exhaustion,
and `narrow_stabilizes` proves mutual inclusion with the reference full-map
narrowing step. The queue invariant records which local checks remain valid;
changing a source invalidates its dependents without assuming monotonicity of
the precision heuristics. The full-sweep operator and its proofs remain in
`Narrowing.v` as a specification and regression reference.

The measure and support proofs are erased by extraction. Finite support key
lists are constructed once; no potential is computed at runtime and these lists
do not impose an iteration allowance.

`incoming_at_exact`, `indexed_incoming_exact`, `update_point_sound`, and
`narrow_sound` prove reachable-state coverage directly for every local descending
update. This avoids assuming monotonicity of all precision heuristics.
The optional narrowed map is **not claimed to satisfy
the one-step inductiveness checker**; `analyze_widening_inductive` gives that
stronger property for the ascending result. `analyze_checked_sound` establishes
reachable-state coverage in either mode, and `analyze_absence_sound` retains the
same absence claim. Narrowing has no checker rejection/retention branch.
All these public proofs print `Closed under the global context`.

[`watercheck/tests/checks.ml`](../../watercheck/tests/checks.ml) additionally checks:

- Rejection of empty certificates, missing entry/successor states, and a
  successor corrupted to exclude an actual assignment.
- Both branches/orientations of all six comparisons, self comparisons, nonzero
  values outside 0/1, and preservation of 260524 under `x <> 123`.
- Integer extrema, overflow bypass of backward arithmetic, positive and negative
  scaling, congruence endpoint alignment, mixed tags, and multi-alias reads.
- Residue widening at exactly 32 and above 32 distinct values, deduplication
  before counting, independent modulus saturation, and absorbing `RAll`.
- Two acyclic 20-alternative branches merge to 40 retained residues with a
  residue ceiling of 1 and immediate interval widening, including an acyclic
  variant containing a `goto`.
- A slowly growing loop widens before reaching 32 residues, preserves an
  unrelated singleton, and performs fewer updates than a patient configuration.
- Narrowing recovers 100 loop-head residues after `RAll`, exceeding the widening
  ceiling of 32, excludes residue 123, and retains every reachable value 0–99.
- An explicit `goto` cycle stabilizes and satisfies the invariant checker.
- Both a loop to 100 and a loop to 1,000,000 stabilize in fewer than 100 updates;
  the latter retains a possible watermark. Trace coverage crosses the saturation
  threshold with narrowing both enabled and disabled.
- Narrowing descent and stabilization, duplicate-label rejection, and both word profiles.
- Recovery of a finite bound and singleton residues through nine copies from a
  deliberately coarse inductive map with 16-element residue sets; three sweeps
  are insufficient, while worklist narrowing recovers both and reaches an inclusion fixpoint.
- Local incoming states retain both alternatives of a branch join. Computed-goto
  propagation from a coarse map also reaches the full-map narrowing fixpoint.
- Inclusion of all observed concrete trace states with narrowing both off and on,
  checking initialized/undefined cells, locations, numeric values, and every
  stored pair constraint. Traces include pointers, alias joins, nested repeat,
  computed goto, faults, repeated reads, and integer wrapping.

[`tests/test_watercheck.py`](../../tests/test_watercheck.py) passes **520** CLI
and differential checks. The differential checks compare the native interpreter
with the extracted concrete oracle on input boundaries, arithmetic and overflow,
normal and ghost goto targets, control flow, independent reads, pointers, and
faults. CLI checks cover classification, invalid options, copy parity, independent
inputs, narrowing, and the supplied examples.

The extraction manifest records source and generated-source SHA-256 hashes,
tool versions, and mappings. The generated core has zero occurrences of
unrealized informative axioms, `Obj.magic`, and `assert false`.
The packaged-source test verifies those hashes, builds and runs the OCaml checks
in a fresh temporary directory, and checks examples 1 and 4 without invoking Rocq
in that phase. A separate phase audits and re-extracts Project 3 without any
Project12 source files and compares the regenerated OCaml hashes.

## Native performance

[`benchmark_results.json`](benchmark_results.json) stores all raw runs and medians.
Reproduce with `make watercheck-benchmark`. Five fresh native processes per case
and setting ran on a Linux x86-64 Intel i9-12900KF machine with about 32 GB RAM.
The runs use 63-bit source integers, input range `[124, 260523]`, widening delay 3,
cyclic residue size ceiling 32, cyclic residue growth delay 2, residue product cap
4096, and bounded reduction interval width at most 256. The table shows the
default mode with narrowing enabled. The JSON records both modes. Times are in
milliseconds. Peak RSS is per process in KiB and includes the OCaml runtime.

| Case | Variables / points | Solver ms | Narrowing ms | Classification ms | Peak RSS KiB | Candidates |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Example 1 | 3 / 10 | 0.134 | 0.178 | 0.012 | 6120 | 0 |
| Example 2 | 3 / 14 | 0.224 | 0.298 | 0.021 | 6940 | 0 |
| Example 3 | 2 / 10 | 0.882 | 0.300 | 0.009 | 7612 | 10 |
| Example 4 | 7 / 28 | 1.639 | 1.518 | 0.274 | 7536 | 4 |
| 200 increments, one variable | 1 / 402 | 3.112 | 2.216 | 0.079 | 7900 | 0 |
| 20 initialized variables | 20 / 40 | 2.126 | 5.402 | 1.463 | 9216 | 0 |
| Ten input-dependent branch joins | 11 / 42 | 7.020 | 6.115 | 0.288 | 8192 | 0 |
| Pointer join/store/load | 5 / 10 | 0.255 | 0.627 | 0.012 | 7372 | 0 |
| Bounded loop to 100 | 1 / 6 | 1.954 | 2.029 | 0.002 | 7616 | 0 |
| Dense computed goto | 4 / 12 | 1.187 | 0.273 | 0.013 | 7496 | 3 |
| Two acyclic 20-value branches | 1 / 80 | 0.790 | 0.523 | 0.002 | 7400 | 0 |

Parsing medians with narrowing enabled are 0.018–0.103 ms. AST conversion/CFG preparation,
whole-pipeline allocation in words, collection counts,
reachable points, stored descriptors, updates, and widening counts are separate
fields in the JSON. Worklist-pop counts, peak queue length, per-filter counters,
and residue cardinality histograms are not instrumented in this baseline.
Timing noise is material, including solver timing differences between the
separately launched narrowing settings; the data does not establish
performance parity with a handwritten analyzer using this same domain.

The adaptive defaults reduce the bounded loop to 12 updates and
3 interval/product widening calls. The previous size-only policy with limit 32
needed 69 updates and 60 calls; before residue acceleration it needed 203 updates
and 194 calls. The current `-no-narrow` solver median is 1.978 ms.
Whole-pipeline allocation without narrowing falls from the historical size-only
policy's 8.9 million to 0.6 million OCaml words. The result continues to exclude 123.

The new acyclic case joins two groups of 20 values and retains all 40 residues.
Its interval/product widening counter does not count residue saturations: that
operator can still be called at acyclic merges while the residue choice is
uncapped. A separate regression uses ceiling 1 and widening delay 0 to check this
preservation explicitly, including a version with an acyclic `goto`. The extra
dependency metadata uses shared map sets, and forward CFGs without `goto` skip
tracking entirely. Worklist timing still includes policy and graph-scan overhead.

Both modes report the same candidate counts on these workloads. Narrowing
is enabled by default. `-no-narrow` selects the ascending baseline.
The bounded loop recovers 100 residues after widening to `RAll`, although its
interval already excluded the watermark before narrowing. The separate coarse-map
regression demonstrates bound and residue recovery across more than three sweeps.

In measurements before the bounded input rule, replacing full sweeps with the
indexed worklist reduced narrowing from 24.582 to 5.590 ms in the 20-variable
case and whole-pipeline allocation from 39.2 million to 20.1 million words.
Small cases pay for index setup and local scheduling. A predecessor shared by
several targets can be evaluated separately for each target.

The raw JSON retains `check_ms`, an independently timed diagnostic on the
ascending result, which is omitted from this table. The production `analyze`
does not invoke that checker: its success is proved by `solve_correct`.
Whole-process RSS and allocation measurements still include the diagnostic.

## Precision and representation limits

The baseline keeps native string AVL keys and two scalar descriptors per ordered
variable pair, including self-pairs. It preserves copies and handles direct
same-variable arithmetic/comparisons exactly, but does not yet implement the
general affine normalizer from the reference Project 2 domain. Other assignments
recompute affected pair constraints from cell values, which can lose correlation.
All these transfers are proved sound. Canonical unordered-pair storage, interning,
an affected-template index, streaming residue arithmetic, and bitsets remain
optional performance improvements.

Joins lose path correlation, finite residue components lose cross-modulus
correlation, overflow can force coarse numeric fallback, and widening can lose
bounds. The residue product cap deliberately trades precision for bounded work.
The well-founded solver runs until its worklist is empty. Every valid input
returns `ABSENT` or `MAYBE`; `UNKNOWN` means invalid formal input only. A `MAYBE`
result needs case-specific explanation; enabling narrowing does not guarantee
an absence result.

## Trust base and manual review guide

Manual review should establish that the formal specification expresses the
intended problem and that the unverified source/input/output boundary preserves
that meaning. The table below lists only components relevant to that trust
boundary. **Unchanged skeleton** means unchanged from the supplied code recorded
in commit `cd2bf60` (`project3 skeleton`).

### What to review manually

| Trust-boundary component | Unchanged from the given skeleton? | What to check |
| --- | --- | --- |
| **Formal semantics and watermark definitions:** [`Semantics.v`](../../src/Project3/Skeleton/Semantics.v), word arithmetic in [`Syntax.v`](../../src/Project3/Skeleton/Syntax.v), and CFG construction/dispatch in [`ControlFlow.v`](../../src/Project3/Skeleton/ControlFlow.v). | **No — our new Rocq specification.** `src/Project3/Skeleton/` is our model of the skeleton, not supplied code. | `eval`, `step`, `reachable`, P1/P2, wrapping, repeat/ghost labels, and goto behavior express the intended source semantics. The theorem uses our compiled CFG, so its agreement with intended source control flow requires review. |
| **The claim being proved:** public theorem statements in [`Soundness.v`](../../src/Project3/Executable/Soundness.v). | **No — newly written by us.** | `analyze_checked_sound` covers formally reachable states; `analyze_absence_sound` excludes P1/P2 for a checked empty candidate list. Confirm that this is the desired claim. |
| **Parsing and labeling:** [`lexer.mll`](../../watercheck/lib/lexer.mll), [`parser.mly`](../../watercheck/lib/parser.mly), and `Cmd.relabel` in [`syntax.ml`](../../watercheck/lib/syntax.ml). | **Yes — unchanged supplied skeleton code.** | These remain trusted for interpreting source text. If the supplied front end is accepted as trusted, there is no new implementation here to audit. Our formal AST and conversion must still agree with its output. |
| **Reference execution behavior:** concrete expression interpreter, CFG, and `trans_intp` in [`analyzer.ml`](../../watercheck/lib/analyzer.ml). | **Yes — these portions are unchanged.** The file's abstract-analysis tail was modified separately. | Use this supplied behavior when reviewing our new formal semantics. This interpreter is a semantic reference and differential-test target; it is not called by the production abstract analysis. |
| **AST and configuration conversion:** [`verified_bridge.ml`](../../watercheck/lib/verified_bridge.ml). | **No — newly written by us.** | Every constructor/operator conversion preserves meaning, labels and integers convert exactly, source width comes from `Sys.int_size`, and the widening delay remains nonnegative for the extracted `N` representation. |
| **Analysis invocation and printed verdict:** the analysis wrappers at the end of [`analyzer.ml`](../../watercheck/lib/analyzer.ml), the `-analyze` path in [`main.ml`](../../watercheck/bin/main.ml), and result formatting in [`verified_bridge.ml`](../../watercheck/lib/verified_bridge.ml). | **No — changed or newly written by us.** The first two files existed in the skeleton, but these analysis paths are our changes. | The CLI invokes the extracted entry point on the parsed program. Only `Checked` with empty candidates prints `ABSENT`; `Unknown`, exceptions, and incomplete results cannot become successful absence. |
| **Extraction configuration and build wiring:** [`ExtractWatercheck.v`](../../extraction/ExtractWatercheck.v), the Watercheck targets in the root [`Makefile`](../../Makefile), and the Dune dependency wiring. | **No — extraction is new, the Makefile is our extended Rocq infrastructure, and the relevant skeleton Dune declarations were modified.** | Standard representation mappings are appropriate and the executable links the freshly extracted core. Abstract arithmetic uses Zarith; source wrapping is modeled in Gallina. Source hashes help detect stale artifacts but do not prove extraction or compiler correctness. |

If the supplied skeleton is accepted as a trusted starting point, the parsing,
labeling, and reference-interpreter rows identify **pre-existing trust**, rather
than new code introduced by our implementation. The new review work is our
specification and theorem statements, the bridge, changed verdict path, and
extraction/build configuration. The unchanged reference interpreter still needs
to be understood well enough to compare it with our formal model.

In particular, confirm these choices in the specification:

- Memory starts empty and distinguishes integers from locations; input
  occurrences are independent, and every nonzero integer is true.
- Source arithmetic wraps at the signed OCaml payload width, while P2 uses an
  unbounded mathematical sum of two distinct integer variables.
- Repeat enters its body before testing; goto handles normal and ghost labels,
  and invalid integer targets terminate.
- Reachability includes initial/final states and prefixes before later faults.
  Watermark absence does not establish termination or fault freedom, and
  `MAYBE` does not establish the existence of a watermark.

The main remaining verification gap is **source-to-model correspondence**.
Parsing, labeling, conversion, and agreement of our formal semantics with the
supplied interpreter do not have a formal end-to-end correctness proof.
Differential tests support that agreement; they do not replace manual review
or a correspondence proof.

### Underlying trusted software

The execution claim also trusts:

- Rocq's kernel and extraction machinery, including the selected standard
  boolean/list/native-string/Zarith extraction mappings.
- OCaml's compiler and runtime, Zarith, and its native arithmetic dependencies
  (including GMP).
- The build chain, operating system, and hardware used to check and execute the
  artifacts.

These are external dependencies, not our additions to the supplied skeleton;
they are normally accepted rather than read in full for this project. The new
public soundness theorems have no logical axioms. Abstract transfers, filters,
the invariant checker, and narrowing have machine-checked proofs, so they do
not need to be accepted as unproved soundness assumptions. Studying them remains
useful for precision and performance. The generated OCaml does not require a
separate function-by-function manual audit if extraction is trusted and its
provenance is established. Proof tactics and tests are not additional logical
axioms: the kernel checks proof terms, while tests supply supplementary evidence.

## AI verification record

AI-assisted implementation was checked as follows:

| Component | Independent validation | Outcome |
| --- | --- | --- |
| Skeleton semantic model and word operations | `make audit`; boundary arithmetic and control-flow differential tests | Kernel checks and native comparisons pass. |
| Finite domain, transfers, F1–F4 filters | Local soundness/reductiveness proofs; `coqchk`; direct filters and trace coverage | Proofs closed under the global context; regressions pass. |
| Solver, certificate boundary, narrowing | Direct worklist inductiveness and both stabilization proofs; narrowing sandwich/coverage; mutated checker inputs | Valid inputs always return a result; both modes cover reachability. |
| Extraction and OCaml bridge | `make watercheck-check`; source hashes; generated placeholder scan; 508 CLI/differential checks | Native OCaml 5.3.0 checks pass; no unresolved extraction primitive. |
| Standalone delivery | `make watercheck-package`; unpacked hash/build/runtime checks | Generated OCaml source archive builds without Rocq. |
| Efficiency and classification | `make watercheck-benchmark`; supplied examples and documented synthetic cases | Raw measurements recorded; precision/performance limits above. |

To reproduce the Project 3 validation and create the submission source archive,
run `make watercheck-package` from the repository root. It runs the Project 3
proof audit, regenerates extraction and provenance, builds OCaml, runs native/CLI
tests, and checks the packaged OCaml build and isolated proof/extraction path.
Run `make audit` separately to include the Project 1/2 regression audit.
No deployment, publication, or source-control commit is part of this task.
