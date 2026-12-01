# Project 3 implementation and evaluation

Validated on 2026-12-01 with Rocq 9.0.1 / Standard Library 9.0.0,
OCaml 5.3.0, Dune 3.24.1, Menhir 20260209, and Zarith 1.14.
The four programs in `watercheck/examples/` are the available supplied suite.
No additional TA suite was available for this evaluation.

## Implemented analyzer

The production path is `-analyze` → `Verified_bridge.analyze` → extracted
`Soundness.analyze`. All abstract interpretation decisions are Gallina code:
AST validation, CFG construction, numeric operations, tagged cells and pointers,
conditional sum/difference relations, filters, queued iteration, widening,
independent invariant checking, stabilizing interval narrowing, and candidate enumeration.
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
reductiveness. Optional interval narrowing runs to stabilization without a round
budget. Its direct reachable-state coverage proof does not require a runtime
invariant acceptance test.

### Soundness-preserving tuning controls

Two analysis controls are exposed at runtime; four further tuning choices are
currently defined in Gallina source. These controls trade precision and
computation cost while preserving soundness. Coarser settings can produce more
`MAYBE` results while keeping reported absence sound.

| Control | Current default | Access | Effect and soundness conditions |
| --- | --- | --- | --- |
| Widening delay | `3` | CLI: `-widen-delay N` | Allows N updates per point before widening. Any finite, nonnegative N is sound; larger delays permit more joins before precision is lost through widening. |
| Narrowing | On | CLI: `-no-narrow` disables it; `-narrow` enables it | Runs interval narrowing to stabilization, potentially recovering precision at additional cost. Reachable-state coverage is proved with narrowing either enabled or disabled. |
| Residue widening limit | `32` distinct residues per modulus | Source: `Scalar.residue_widen_limit` | A deduplicated union above the limit becomes `RAll`, independently in each component. Any nonnegative limit is sound; smaller limits saturate sooner, while larger limits retain more residue information. Ordinary joins are unchanged. |
| Residue arithmetic product cap | `4096` input pairs | Source: `Scalar.capped_operation` | When the estimated residue Cartesian product exceeds the cap, return `RAll` for that component. Any nonnegative cap is sound; changing it trades enumeration work against precision. |
| Finite reduction span | `256` | Source: `Scalar.project_finite` | Enumerates intervals satisfying `u-l <= 256`, including at most 257 integer values, to refine residues. Any nonnegative span is sound; smaller spans skip more reductions, while larger spans allow enumeration over wider intervals. |
| Interval widening thresholds | Word bounds, `0`, `122`, `123`, `124`, and source literals with their neighbors | Source: `Solver.thresholds` | Any finite threshold list preserves soundness and stabilization. More thresholds permit more intermediate widening stages; an empty list gives widening directly to infinite endpoints when bounds expand. |

The three numeric source constants and residue operations are in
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
| `examples/3.d` | MAYBE | 12 | Six P1 candidates for `y`, six P2 candidates for `x,y`. Input can actually cause either property. |
| `examples/4.d` | MAYBE | 4 | P1 for `xp` at L24, L26, G27, END. The concrete final value is 260524 = 260401 + 123. |

In example 3 the loop executes six times. At END, `x=-1` and
`y=input+6` modulo the source word width. Input 117 gives final `y=123`
(P1); input 118 gives final `y=124`, hence `x+y=123` (P2).
These are possible watermarks, not established spurious alarms. The candidate
points are L5, L6, L7, L8, G9, and END for both properties.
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
Residue widening canonicalizes the union and replaces each component containing
more than 32 distinct residues with `RAll`, independently for moduli 109 and
2389. Interval/congruence components remain available. Ordinary joins retain
all residues. `cap_residue_set_sound` proves coverage, `cap_residue_set_bounded`
proves the retained size bound, and `residue_widen_progress` extends the rank
proof to the cardinality-threshold operator.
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

Narrowing is enabled by default. `-no-narrow` disables `Narrowing.narrow`, and
`-narrow` explicitly enables it; neither takes a numeric round argument. Standard
interval narrowing fills infinite endpoints from incoming contributions and
keeps finite endpoints fixed; normalization may produce bottom. The operator
also narrows interval coordinates in the sum/difference descriptors. Congruence,
residue, location and undefinedness components remain fixed. Points with no
incoming abstract state disappear. The operator satisfies the semantic sandwich
law and is reductive in the executable inclusion order.

Each present point contributes one unit of structural potential; each nonempty
interval contributes one plus its number of infinite endpoints. Potential is
summed over the original finite support. `narrow_invariant_decreases` proves
that every step which fails the stabilization test strictly decreases this
potential. `narrow_stabilizes` proves that the returned map and its next narrowing
step include each other. The measure and support proofs are erased by extraction. Finite support key
lists are constructed once and passed through the loop; no potential is computed
at runtime and these lists do not impose an iteration allowance.

`incoming_sound`, `narrowing_step_sound`, and `narrow_sound` prove reachable-state
coverage directly for every descending step. This avoids assuming monotonicity
of all precision heuristics. The optional narrowed map is **not claimed to satisfy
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
- Both a loop to 100 and a loop to 1,000,000 stabilize in fewer than 100 updates;
  the latter retains a possible watermark. Trace coverage crosses the saturation
  threshold with narrowing both enabled and disabled.
- Narrowing descent and stabilization, duplicate-label rejection, and both word profiles.
- Recovery of a finite bound through nine copies from a deliberately coarse
  inductive map; three sweeps are insufficient, while unbounded narrowing
  recovers the final bound and reaches an inclusion fixpoint.
- Inclusion of all observed concrete trace states with narrowing both off and on,
  checking initialized/undefined cells, locations, numeric values, and every
  stored pair constraint. Traces include pointers, alias joins, nested repeat,
  computed goto, faults, repeated reads, and integer wrapping.

[`tests/test_watercheck.py`](../../tests/test_watercheck.py) passes **504** CLI
and differential checks. Of these, 480 compare the unchanged skeleton interpreter
with the extracted, proved concrete oracle: all nine binary operations on all
pairs from seven boundary values, unary operations, normal/ghost goto targets,
control flow, independent reads, pointers, and faults. The remaining checks cover
CLI classification, rejection of the removed `-fuel` option, invalid input/options, copy parity,
independent inputs, narrowing, and the supplied examples. The bounded oracle
does not establish soundness for untested inputs; the Rocq proof does.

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
Settings: 63-bit source integers, no analysis step limit, widening delay 3, residue widening
limit 32 distinct values per modulus, residue product cap 4096, bounded reduction
interval width at most 256. The table uses narrowing
off (`-no-narrow`) to show the ascending baseline; the CLI now enables narrowing
by default. Both modes are measured in the JSON. Times are milliseconds; RSS is per-process peak KiB
from GNU time and includes the OCaml runtime.

| Case | Variables / points | Solver ms | Checker ms | Classification ms | Peak RSS KiB | Candidates |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Example 1 | 3 / 10 | 0.118 | 0.146 | 0.010 | 5700 | 0 |
| Example 2 | 3 / 14 | 0.915 | 1.004 | 0.083 | 6116 | 0 |
| Example 3 | 2 / 10 | 3.450 | 1.277 | 0.038 | 7440 | 12 |
| Example 4 | 7 / 28 | 5.767 | 4.366 | 0.526 | 7404 | 4 |
| 200 increments, one variable | 1 / 402 | 3.515 | 1.065 | 0.042 | 7524 | 0 |
| 20 initialized variables | 20 / 40 | 3.476 | 12.462 | 1.512 | 8568 | 0 |
| Ten input-dependent branch joins | 11 / 42 | 8.434 | 7.476 | 0.354 | 7896 | 166 |
| Pointer join/store/load | 5 / 10 | 0.563 | 0.906 | 0.064 | 6292 | 12 |
| Bounded loop to 100 | 1 / 6 | 32.313 | 0.754 | 0.001 | 7648 | 0 |
| Dense computed goto | 4 / 12 | 1.435 | 1.286 | 0.031 | 7540 | 3 |

Parsing medians are 0.017–0.352 ms in these runs. AST conversion/CFG preparation,
narrowing, whole-pipeline allocation in words, collection counts,
reachable points, stored descriptors, updates, and widening counts are separate
fields in the JSON. Worklist-pop counts, peak queue length, per-filter counters,
and residue cardinality histograms are not instrumented in this baseline.
Timing noise is material, including solver timing differences between the
separately launched narrowing settings; the data does not establish
performance parity with a handwritten analyzer using this same domain.

With the residue widening limit set to 32, the loop performs 69 updates and 60
widening applications. Before this change it performed 203 updates and 194
widening applications: intervals widened quickly, but residue sets grew one
value at a time. The measured solver median with narrowing off falls from 134.429 ms
to 32.313 ms, about 4.2 times faster. Whole-pipeline allocation
falls from 31.3 million to 8.9 million OCaml words. Filtering can still recover
finite residues from interval bounds, and the result continues to exclude 123.
The 20-variable case allocates about 15.4 million words, reflecting the domain's
quadratic relational cost despite much smaller peak live memory.

Narrowing to stabilization preserves every candidate count in this suite.
Its median cost is about 1.8 ms in example 3, 2.6 ms in example 4,
0.8 ms in the bounded loop, and 25.2 ms in the 20-variable case.
Candidate counts alone do not prove equality of the abstract maps. Narrowing
is enabled by default; `-no-narrow` selects the cheaper ascending baseline.
The separate coarse-map regression demonstrates actual bound recovery across
more than three sweeps.

The `check_ms` phase is an independently timed diagnostic on the ascending
result. The production `analyze` no longer invokes that checker: its success is
proved by `solve_correct`. Summing all benchmark phase timings therefore includes
an extra checker cost which ordinary CLI analysis does not pay.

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
| Extraction and OCaml bridge | `make watercheck-check`; source hashes; generated placeholder scan; 504 CLI/differential checks | Native OCaml 5.3.0 checks pass; no unresolved extraction primitive. |
| Standalone delivery | `make watercheck-package`; unpacked hash/build/runtime checks | Generated OCaml source archive builds without Rocq. |
| Efficiency and classification | `make watercheck-benchmark`; supplied examples and documented synthetic cases | Raw measurements recorded; precision/performance limits above. |

To reproduce the Project 3 validation and create the submission source archive,
run `make watercheck-package` from the repository root. It runs the Project 3
proof audit, regenerates extraction and provenance, builds OCaml, runs native/CLI
tests, and checks the packaged OCaml build and isolated proof/extraction path.
Run `make audit` separately to include the Project 1/2 regression audit.
No deployment, publication, or source-control commit is part of this task.
