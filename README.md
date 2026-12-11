# Generic program analyses for D

Rocq formalization of Exercises 1 and 2 in the
[Project 1 solution](doc/project1/project1_solution.tex): transitional analysis
and a definitional interpreter. The [Project 2 solution](doc/project2/project2_solution.tex)
instantiates the framework with a watermark domain and proves sound absence
checks for the two watermark properties.
Both analyses and their soundness proofs take an `AbstractDomain` record containing the
abstract memory CPO, abstract union, Galois connection, whole-memory transfers, and their
monotonicity and soundness proofs. The implementation uses the Rocq standard
library.

The lecture notes in [`doc/lecture slide/`](doc/lecture%20slide/) are from
[Kwangkeun Yi's Program Analysis course](https://kwangkeunyi.snu.ac.kr/4541.664A/26/).

## Dependencies

- Rocq 9.0.1 and Rocq Standard Library 9.0.0 (`rocq-core` and `rocq-stdlib` in opam).
- Coq compatibility binaries 9.0.1 (`coq-core` in opam), used by the Makefile.
- GNU Make and a Unix shell with standard utilities, including `find`, `sort`, and `cmp`.
- Python 3.12 or newer for extraction provenance, tests, and packaging; GNU time
  (`/usr/bin/time`) for native benchmarks.

For an existing opam switch, install the tested Rocq packages with:

```sh
opam install rocq-core.9.0.1 rocq-stdlib.9.0.0 coq-core.9.0.1
eval "$(opam env)"
```

The build uses `rocq` and `coq_makefile`; `make audit` also uses `coqtop` and
`coqchk`. These commands must be on `PATH`. All proof imports come from the
standard library or this repository; no additional Rocq libraries are required.

## Build

Verified with Rocq 9.0.1, Standard Library 9.0.0, OCaml 5.4.1, and GNU Make 4.4.1:

```sh
make          # all definitions, proofs, and examples
make core     # all non-example theories, across both project groups
make project12       # Project 1/2 plus shared arithmetic
make project3        # Project 3 plus shared arithmetic; no Project12 dependency
make audit-project12 # Project 1/2 assumptions and kernel checks
make audit-project3  # Project 3 assumptions, kernel checks, dependency boundary
make audit           # both audits
make clean
```

## Watercheck

The default `watercheck -analyze` entry point uses Project 4 mathematical
integers, finite variable-jump targets, and affine substitution for stored pair
sums and differences. Finite jump edges filter the incoming state by their
literal before dispatch, including literals that lead to `End`.
The analyzer normalizes affine assignments and evaluates the
substituted pair expressions in the incoming state.
The solver uses dependency ancestry
to detect cycles for residue widening in both integer modes. Rocq proves the
jump pruning sound under the assignment's address restriction, which is erased
on extraction.
[Project 4 plan](doc/project4/project4_plan.md) ·
[Benchmark results](doc/project4/results.md)

### Project 3 baseline

The Project 3 baseline runs the analyzer extracted from Rocq. The core models
the supplied skeleton's initially empty, tagged memory, primitive comparisons,
computed goto, and signed machine integer wrapping. On this 64-bit platform,
source integers have 63 bits. Abstract arithmetic uses checked machine
operations with exact binary arithmetic as a fallback.

Each `readInt` independently returns an integer in `[124, 260523]` inclusive.
Its abstract value keeps that interval, congruence `Cong 1 0`, and all residues
modulo both 109 and 2389. The concrete interpreter rejects values outside the
input range.

Watercheck requires 64-bit OCaml **5.3.0**, Dune **3.17 or newer**, and Menhir.
Create its local switch once, independently of the Rocq toolchain:

```sh
cd watercheck
opam switch create . ocaml-base-compiler.5.3.0 --no-switch --no-install
opam install . --deps-only --switch=.
cd ..
```

Run the switch-creation command only once per checkout. The local compiler and
packages live in `watercheck/_opam/`; both `_opam/` and Dune's `_build/` are
ignored by Git. `--no-switch` preserves the globally selected opam switch.

From the repository root, with the Rocq tools on `PATH`:

```sh
make watercheck          # prove the core, regenerate OCaml, build natively
make watercheck-check    # Project 3 proof audit, regeneration, native/CLI tests
watercheck/_build/default/bin/main.exe -analyze -stats watercheck/examples/4.d
watercheck/_build/default/bin/main.exe -analyze -no-narrow watercheck/examples/3.d
```

`Analyzer.watermarks` returns `(Cmd.lbl * Loc.t) list`. With `-analyze`, the CLI
prints one line of `(label, location)` entries separated by `; `. Normal and
ghost labels print as numbers, and the final point prints as `end`. Each
possible P1 variable contributes one entry and each possible P2 pair contributes
an entry for each variable. Duplicate entries are removed. An empty line excludes
both watermark properties at every reachable point. Invalid programs exit with
an error.
P1 means `x mod 260401 = 123`; P2 means two distinct integer variables have
mathematical sum 123. Analysis includes execution prefixes, including programs
that later fault; absence does not assert fault freedom or program termination.

`-widen-delay N` delays interval/product widening (default 20 updates per point).
Residue widening is adaptive:

- Acyclic merges retain their finite residue unions, including unions above 32.
- `-residue-limit N` sets a size ceiling for growing components on detected
  dependency cycles (default 32 distinct residues per modulus).
- `-residue-delay N` tolerates N prior residue-growing cyclic updates at a point
  before further growth widens to `RAll`, even below the size ceiling (default 2).
- Stable components retain their information, including when another variable
  causes repeated loop updates. Both residue controls apply when widening begins.

The solver records dependencies between changed source and destination states;
a contribution which closes such a dependency cycle supplies loop evidence.
This also handles `goto` cycles. Limits are applied after deduplication,
independently for the two moduli. All three numeric CLI controls are nonnegative.
A ceiling above 2389 has the same size effect as 2389; the growth delay still
applies. Interval/congruence constraints remain available.

By default, Watercheck narrows to stabilization only when the widening result
contains a candidate. Use `-narrow-if-maybe` to select this mode explicitly,
`-narrow` to always narrow, or `-no-narrow` to skip narrowing. The conditional
mode stops its first scan at the first candidate and reuses the widening result.
`-stats` prints updates, widening count, and the count of internal P1 and P2
candidates to stderr.

```sh
watercheck/_build/default/bin/main.exe -analyze \
  -widen-delay 10 -residue-limit 64 -residue-delay 2 program.d
```

Both analysis phases terminate without fuel or a step limit.
[`WideningLaws.v`](src/Project3/Executable/WideningLaws.v) proves that the actual
threshold/product widening decreases a well-founded descriptor rank.
[`Solver.v`](src/Project3/Executable/Solver.v) combines that rank with the finite
widening delay and queue length. [`SolverCorrect.v`](src/Project3/Executable/SolverCorrect.v)
proves that the completed worklist satisfies the independent invariant checker.
The solver uses the proved widening directly, without a runtime progress guard
or an invariant-rejection result.

[`Narrowing.v`](src/Project3/Executable/Narrowing.v) replaces infinite interval
endpoints with incoming bounds, keeps finite endpoints fixed, and intersects
each residue component with its incoming set. Residue narrowing can recover
finite sets larger than the widening ceiling: the loop to 100 recovers all 100
loop-head residues after widening to `RAll`. Congruences, addresses, and
undefinedness remain fixed.
[`NarrowingWorklist.v`](src/Project3/Executable/NarrowingWorklist.v) runs this
operator at individual points, using a predecessor index built once. Changed
points requeue their dependents; stable points retain their original memory.
Map alignment detects changes locally without a separate whole-invariant scan.
A lexicographic measure combines the structural interval/residue potential
with queue length and proves stabilization modulo inclusion. Reachable-state coverage is proved
directly through this descent; the narrowed map is not assumed to pass the
one-step inductiveness checker. No runtime validation/rejection branch is used.
The concrete test oracle has a separate execution budget because source programs
can loop forever.

The existing `-pp`, `-tab`, and `-tintp` options remain available. Example 3's
concrete execution reads one integer:

```sh
printf '124\n' | watercheck/_build/default/bin/main.exe -tintp watercheck/examples/3.d
```

Examples 1 and 2 print empty lines. Examples 3 and 4 print candidate locations.
See the [implementation plan](doc/project3/project3_plan.md),
[evaluation and verification record](doc/project3/evaluation.md), and
[reproducible measurements](doc/project3/benchmark_results.json).

`make watercheck-package` checks Project 3 and creates
`_build/watercheck-source.tar.gz`, including fresh generated `.ml/.mli`, source
hashes, shared/Project 3 proofs, and build instructions. Project 1/2 sources are
excluded. The package check also proves and re-extracts the core in isolation
with no `src/Project12/` directory. After unpacking, `dune build` inside
`watercheck/` needs only the OCaml dependencies; Rocq is needed to regenerate
or audit the core. Generated files are ignored during development and must be
regenerated with `make watercheck` before the first Dune build in a clean checkout.

The public soundness and totality theorems in [Soundness.v](src/Project3/Executable/Soundness.v) are closed
under the global context and checked by `make audit-project3`.
[MachineInt.v](src/Project3/Executable/MachineInt.v) proves the successful
`Sint63` operations return the corresponding exact integer results. The
executable also trusts the skeleton parser and labeler, the structural OCaml
bridge, the arithmetic mappings and their local OCaml runtime, Rocq extraction,
and OCaml. The extracted concrete interpreter is a
bounded test oracle, separate from the production solver.

### Benchmarks

From the repository root, with the Rocq tools on `PATH` and the Watercheck local
opam switch configured as above, run:

```sh
make watercheck-check      # verify proofs and run tests
make watercheck-benchmark  # build and benchmark the native analyzer
```

The benchmark runner requires Linux (`/proc/cpuinfo` and `/proc/meminfo`) and
GNU time at `/usr/bin/time`. It runs eleven cases (the four supplied examples and
seven synthetic programs, including a 40-alternative acyclic join), each with narrowing off and on, using five
fresh native processes per setting. It prints progress and overwrites
[`doc/project3/benchmark_results.json`](doc/project3/benchmark_results.json)
with raw runs, medians, phase timings, allocation statistics, peak RSS, and
machine/toolchain metadata.

After building the benchmark executable with `make watercheck-benchmark`,
customize the repetition count and output location with:

```sh
python3 scripts/benchmark_watercheck.py \
  --repetitions 20 \
  --widen-delay 10 --residue-limit 64 --residue-delay 2 \
  --output /tmp/watercheck-benchmarks.json
```

To measure one custom `.d` program and print phase timings and allocation
statistics as JSON, run:

```sh
watercheck/_build/default/tests/checks.exe --benchmark path/to/program.d false
```

The boolean enables narrowing (`true`) or disables it (`false`). Append
`WIDEN_DELAY RESIDUE_LIMIT RESIDUE_DELAY` to override the policy for that run.
The phase timings measure CPU time. The Python runner records wall-clock time.
This direct invocation produces one measurement; the Python runner adds
repetitions, peak RSS, and report metadata.

## Sources

| Directory | Contents |
| --- | --- |
| `src/Common/` | Reused constructive residue, interval, and congruence arithmetic and proofs; shared by both project groups. No dependency on either group's language or analysis. |
| `src/Project12/` | Project 1/2 foundations, language, abstract analyses, classical abstraction/domain specifications, and regression proofs. Excluded from Project 3 extraction. |
| `src/Project3/Skeleton/` | Skeleton-matching syntax, tagged partial-memory semantics, CFG, word arithmetic, and proved test oracle. |
| `src/Project3/Executable/` | Finite-map abstract domain, refined filters, worklist solver with proved stabilization, independent invariant checker, and public executable soundness theorems. |
| `src/Project3/Examples/` | Project 3 computed regressions and its separate assumptions audit; not extraction roots. |
| `extraction/`, `watercheck/` | Extraction configuration, generated core, and the OCaml CLI. |

Project 3 reuses arithmetic developed for Project 2 through `src/Common/`; it
does not import the old Project 1/2 language, CPO framework, or abstract
interpreter. `make watercheck-extract` builds only Common and Project 3 core
theories. Rocq erases proofs and extracts the computational dependency closure
of the entry points in `extraction/ExtractWatercheck.v`, rather than every
definition in those source files. The concrete oracle is an explicit test entry
point in the generated library; it is not called by the production analyzer.

`python3 scripts/rocq_dependencies.py` lists the actual extraction file closure;
`--check` rejects any Project12 import. The extraction manifest records that
closure and hashes only relevant proof/build/interface sources. Merely moving
files was insufficient: scalar descriptors/classification and constructive
numeric proofs were factored out of the old mixed specification modules.

Within `src/Project3/`, each definition/proof file puts `(* Definitions. *)`
first and `(* Lemmas and theorems. *)` afterward. Constructive proofs that form
part of executable definitions (decidable equality and solver termination
obligations) stay attached to those definitions. `Examples/Assumptions.v` is an
audit-only file. This organization does not introduce extra Rocq sections or
change the extracted implementation.

In the Project 1/2 specification, classical choice is used
to select descriptor abstractions of arbitrary predicate sets; arbitrary joins
use those abstractions. The assumptions audit reports these dependencies
explicitly. No proof is admitted, and no finite-height or widening assumption
is required.

The original Project 1/2 expressions provide `ESub`, `EEq`, `ENeq`, `ELe`, `EGt`, and `EGe` as
abbreviations for the core arithmetic and `<` expressions. Scoped notation
supports `+`, `*`, unary `-`, `<`, and all six derived operators, for example
`(EVar X <= EInt 3)%expr`. Abbreviations can occur at any depth, as in
`((EVar X - EInt 1) >= (EVar X - EInt 1))%expr`, and their results can be used
in arithmetic. Equality expands to `(a <= b) * (b <= a)`;
inequality (`<>`) expands to `(a < b) + (b < a)`. These have the usual `0`/`1`
meaning when each operand has a unique value in the current memory, including
all expressions without `ERead`. Both expansions duplicate their operands:
copied reads are independent, and `<>` can then also return `2`.

Project 2 follows the write-up under `src/Project12/Watermark/`, re-exporting
shared arithmetic from `src/Common/`. `make audit-project12` checks these modules
and their examples with `Print Assumptions` and `coqchk`.

## Definition and theorem locations

### Projects 1 and 2

| Part | Declaration | File |
| --- | --- | --- |
| Program syntax | `Program` | [src/Project12/Language/Syntax.v](src/Project12/Language/Syntax.v) |
| Expression sugar | `ESub`, `EEq`, `ENeq`, `ELe`, `EGt`, `EGe` | [src/Project12/Language/Syntax.v](src/Project12/Language/Syntax.v) |
| Exercise 1: collecting semantics | `Reach` | [src/Project12/Language/Semantics.v](src/Project12/Language/Semantics.v) |
| Exercise 1: abstract semantics | `Reach_sharp` | [src/Project12/Abstract/Transition.v](src/Project12/Abstract/Transition.v) |
| Exercise 1: soundness theorem | `reachability_sound` | [src/Project12/Abstract/TransitionSound.v](src/Project12/Abstract/TransitionSound.v) |
| Exercise 2: collecting interpreter | `outputs` | [src/Project12/Language/Interpreter.v](src/Project12/Language/Interpreter.v) |
| Exercise 2: abstract interpreter | `outputs_sharp` | [src/Project12/Abstract/Interpreter.v](src/Project12/Abstract/Interpreter.v) |
| Exercise 2: interpreter soundness theorem | `outputs_sound` | [src/Project12/Abstract/InterpreterSound.v](src/Project12/Abstract/InterpreterSound.v) |
| --- | --- | --- |
| Project 2: abstract memory | `WaterMemory` | [src/Project12/Watermark/AbstractMemory.v](src/Project12/Watermark/AbstractMemory.v) |
| Project 2: expression evaluation | `eval_expr` | [src/Project12/Watermark/Operators.v](src/Project12/Watermark/Operators.v) |
| Project 2: expression soundness | `eval_expr_sound` | [src/Project12/Watermark/OperatorProperty.v](src/Project12/Watermark/OperatorProperty.v) |
| Project 2: memory operators | `assign_op`, `store_op`, `assume_op`, `target_op` | [src/Project12/Watermark/Operators.v](src/Project12/Watermark/Operators.v) |
| Project 2: operator soundness | `assign_op_sound`, `store_op_sound`, `assume_op_sound`, `target_op_sound` | [src/Project12/Watermark/OperatorProperty.v](src/Project12/Watermark/OperatorProperty.v) |
| Project 2: domain instance | `specification_domain` | [src/Project12/Watermark/Domain.v](src/Project12/Watermark/Domain.v) |
| Project 2: invariant certificate soundness | `checked_invariant_absence` | [src/Project12/Watermark/Domain.v](src/Project12/Watermark/Domain.v) |

### Project 3

| Part | Declaration | File |
| --- | --- | --- |
| Concrete semantics and watermark properties | `reachable`, `P1`, `P2` | [Semantics.v](src/Project3/Skeleton/Semantics.v) |
| Abstract memory and concretization | `abstract_memory`, `gamma` | [Memory.v](src/Project3/Executable/Memory.v) |
| Abstract transfers and soundness | `successors`, `local_simulation` | [Transfer.v](src/Project3/Executable/Transfer.v) |
| Widening stabilization | `state_widen_decreases`, `widening_stabilizes` | [WideningLaws.v](src/Project3/Executable/WideningLaws.v) |
| Ascending solver and termination | `solve`, `solve_stabilizes` | [Solver.v](src/Project3/Executable/Solver.v) |
| Solver invariant correctness | `solve_correct` | [SolverCorrect.v](src/Project3/Executable/SolverCorrect.v) |
| Narrowing and its guarantees | `narrow`, `narrow_sound`, `narrow_stabilizes` | [NarrowingWorklist.v](src/Project3/Executable/NarrowingWorklist.v) |
| Watermark classification and absence | `candidates`, `candidates_absent` | [Watermarks.v](src/Project3/Executable/Watermarks.v) |
| Public analyzer and soundness | `analyze`, `analyze_checked_sound`, `analyze_absence_sound` | [Soundness.v](src/Project3/Executable/Soundness.v) |
| Valid-input totality | `analyze_valid_total`, `analyze_unknown_iff_invalid` | [Soundness.v](src/Project3/Executable/Soundness.v) |
