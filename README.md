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

## Watercheck (Project 3)

The OCaml skeleton lives in `watercheck/`. It requires OCaml **5.3.0**,
Dune **3.17 or newer**, and Menhir. Create a local opam switch so this
compiler is selected for Watercheck independently of the Rocq toolchain:

```sh
cd watercheck
opam switch create . ocaml-base-compiler.5.3.0 --no-switch --no-install
opam install . --deps-only --switch=.
```

Run the switch-creation command only once per checkout. The local compiler and
packages live in `watercheck/_opam/`; both `_opam/` and Dune's `_build/` are
ignored by Git. `--no-switch` preserves the globally selected opam switch.

Use `opam exec` to build and run with the local compiler, even if the current
shell still has another switch on `PATH`:

```sh
opam exec --switch=. -- dune build
opam exec --switch=. -- dune exec watercheck -- -pp -tab examples/4.d
opam exec --switch=. -- dune exec watercheck -- -tintp examples/4.d
```

`-pp` prints the labeled program, `-tab` prints the label table, and `-tintp`
runs the concrete interpreter. Example 3 reads one integer from standard input:

```sh
printf '0\n' | opam exec --switch=. -- dune exec watercheck -- -tintp examples/3.d
```

Setup verified with OCaml 5.3.0, Dune 3.24.1, and Menhir 20260209:
`dune build` succeeded, all four concrete examples matched their expected final
memories (input `0` for example 3), and `-pp -tab` succeeded on example 4.

The abstract analyzer is still a skeleton: `-analyze` reaches an unimplemented
function. Successful builds and concrete example runs validate the build setup;
they do not validate the abstract analysis.

## Sources

| Directory | Contents |
| --- | --- |
| `src/Foundations/` | Predicate sets, CPOs, least fixed points, and the Kleene theorem. |
| `src/Language/` | Syntax, concrete transitions, and the collecting interpreter. |
| `src/Abstract/` | The shared domain record, both abstract analyses, and soundness. |
| `src/Watermark/` | Residue sets, interval/congruence template constraints, the Project 2 domain instance, and watermark absence proofs. |
| `src/Examples/` | Domain instances, proved semantic examples, an end-to-end watermark certificate, and the assumptions audit. |

Arithmetic and operator definitions are executable. Classical choice is used
to select descriptor abstractions of arbitrary predicate sets; arbitrary joins
use those abstractions. The assumptions audit reports these dependencies
explicitly. No proof is admitted, and no finite-height or widening assumption
is required.

Expressions provide `ESub`, `EEq`, `ENeq`, `ELe`, `EGt`, and `EGe` as
abbreviations for the core arithmetic and `<` expressions. Scoped notation
supports `+`, `*`, unary `-`, `<`, and all six derived operators, for example
`(EVar X <= EInt 3)%expr`. Abbreviations can occur at any depth, as in
`((EVar X - EInt 1) >= (EVar X - EInt 1))%expr`, and their results can be used
in arithmetic. Equality expands to `(a <= b) * (b <= a)`;
inequality (`<>`) expands to `(a < b) + (b < a)`. These have the usual `0`/`1`
meaning when each operand has a unique value in the current memory, including
all expressions without `ERead`. Both expansions duplicate their operands:
copied reads are independent, and `<>` can then also return `2`.

Project 2 follows the write-up in seven modules under `src/Watermark/`.
`make audit` checks these modules and the examples with `Print Assumptions`
and `coqchk`.

## Definition and theorem locations

| Part | Declaration | File and line |
| --- | --- | --- |
| Program syntax | `Program` | [src/Language/Syntax.v:69](src/Language/Syntax.v#L69) |
| Expression sugar | `ESub`, `EEq`, `ENeq`, `ELe`, `EGt`, `EGe` | [src/Language/Syntax.v:15](src/Language/Syntax.v#L15) |
| Exercise 1: collecting semantics | `Reach` | [src/Language/Semantics.v:95](src/Language/Semantics.v#L95) |
| Exercise 1: abstract semantics | `Reach_sharp` | [src/Abstract/Transition.v:114](src/Abstract/Transition.v#L114) |
| Exercise 1: soundness theorem | `reachability_sound` | [src/Abstract/TransitionSound.v:68](src/Abstract/TransitionSound.v#L68) |
| Exercise 2: collecting interpreter | `outputs` | [src/Language/Interpreter.v:42](src/Language/Interpreter.v#L42) |
| Exercise 2: abstract interpreter | `outputs_sharp` | [src/Abstract/Interpreter.v:35](src/Abstract/Interpreter.v#L35) |
| Exercise 2: interpreter soundness theorem | `outputs_sound` | [src/Abstract/InterpreterSound.v:69](src/Abstract/InterpreterSound.v#L69) |
| --- | --- | --- |
| Project 2: abstract memory | `WaterMemory` | [src/Watermark/AbstractMemory.v:118](src/Watermark/AbstractMemory.v#L118) |
| Project 2: expression evaluation | `eval_expr` | [src/Watermark/Operators.v:151](src/Watermark/Operators.v#L151) |
| Project 2: expression soundness | `eval_expr_sound` | [src/Watermark/OperatorProperty.v:343](src/Watermark/OperatorProperty.v#L343) |
| Project 2: memory operators | `assign_op`, `store_op`, `assume_op`, `target_op` | [src/Watermark/Operators.v:172](src/Watermark/Operators.v#L172) |
| Project 2: operator soundness | `assign_op_sound`, `store_op_sound`, `assume_op_sound`, `target_op_sound` | [src/Watermark/OperatorProperty.v:378](src/Watermark/OperatorProperty.v#L378) |
| Project 2: domain instance | `specification_domain` | [src/Watermark/Domain.v:20](src/Watermark/Domain.v#L20) |
| Project 2: invariant certificate soundness | `checked_invariant_absence` | [src/Watermark/Domain.v:62](src/Watermark/Domain.v#L62) |
| --- | --- | --- |
