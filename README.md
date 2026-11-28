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
make core     # definitions and generic proofs
make audit    # Print Assumptions and independent kernel checking
make clean
```

## Sources

| Directory | Contents |
| --- | --- |
| `src/Foundations/` | Predicate sets, CPOs, least fixed points, and the Kleene theorem. |
| `src/Language/` | Syntax, concrete transitions, and the collecting interpreter. |
| `src/Abstract/` | The shared domain record, both abstract analyses, and soundness. |
| `src/Watermark/` | Residue sets, interval/congruence template constraints, the Project 2 domain and transfers, and watermark absence proofs. |
| `src/Examples/` | Domain instances, proved semantic examples, an end-to-end watermark certificate, and the assumptions audit. |

Arithmetic and transfer definitions are executable. Classical choice is used
to select descriptor abstractions of arbitrary predicate sets; arbitrary joins
use those abstractions. The assumptions audit reports these dependencies
explicitly. No proof is admitted, and no finite-height or widening assumption
is required.

Project 2 follows the write-up in five files:

- `src/Watermark/AbstractMemory.v`: descriptor domains, concretization and
  classical abstraction, templates, a single `WaterMemory` record storing
  `Residues` and `Scalar`, and Galois connections
  (Section 1). Definitions and properties are separate blocks.
- `src/Watermark/Numeric.v`: residue, interval, congruence, scalar, and value
  arithmetic and its properties
  (Section 2). Definitions and properties are separate blocks.
- `src/Watermark/Operators.v`: affine normalization, expression evaluation,
  template substitution, assignment, stores, guards, and computed goto (Section 3).
  Input and dereference occurrences are independent affine atoms; normalization
  is also attempted within subexpressions. Comparisons normalize the operand
  difference and test its negative and nonnegative parts for emptiness using
  both intervals and congruences. This file contains definitions only.
- `src/Watermark/OperatorProperty.v`: monotonicity and soundness proofs for
  the executable operators.
- `src/Watermark/Domain.v`: the `specification_domain` instance of the generic
  `AbstractDomain` record and watermark absence theorems for the generic analysis.
  Definitions and properties are separate blocks.

The domain uses the practical operators from the write-up. It uses the generic
transition and interpreter frameworks without a separate watermark analyzer.
`src/Examples/ExecutableExamples.v` checks the executable arithmetic and
operators; `src/Examples/TexAlignment.v` checks the interval table, address
classification, and the five precision limitations in Section 4.
`src/Examples/WatermarkExamples.v` includes the generic invariant certificate.

`make audit` checks all five modules and the examples with `Print Assumptions`
and `coqchk`.

## Definition and theorem locations

| Part | Declaration | File and line |
| --- | --- | --- |
| Program syntax | `Program` | [src/Language/Syntax.v:41](src/Language/Syntax.v#L41) |
| Exercise 1: collecting semantics | `Reach` | [src/Language/Semantics.v:94](src/Language/Semantics.v#L94) |
| Exercise 1: abstract semantics | `Reach_sharp` | [src/Abstract/Transition.v:114](src/Abstract/Transition.v#L114) |
| Exercise 1: soundness theorem | `reachability_sound` | [src/Abstract/TransitionSound.v:68](src/Abstract/TransitionSound.v#L68) |
| Exercise 2: collecting interpreter | `outputs` | [src/Language/Interpreter.v:42](src/Language/Interpreter.v#L42) |
| Exercise 2: abstract interpreter | `outputs_sharp` | [src/Abstract/Interpreter.v:35](src/Abstract/Interpreter.v#L35) |
| Exercise 2: interpreter soundness theorem | `outputs_sound` | [src/Abstract/InterpreterSound.v:69](src/Abstract/InterpreterSound.v#L69) |
