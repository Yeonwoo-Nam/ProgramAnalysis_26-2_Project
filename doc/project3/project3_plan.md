# Project 3: a verified Watercheck executable

Date: 2026-11-30. Status: implemented and validated baseline. The design below
records the intended architecture; the implementation choices and measured
limits are recorded here and in [evaluation.md](evaluation.md).

## 1. Objective and scope

Implement the Project 2 analysis as an efficient executable program written in
Rocq/Gallina, prove its soundness, extract it to OCaml, and use that generated
code as the analyzer inside the supplied `watercheck` skeleton.

The deliverable is an executable whose accepted analysis results come from the
proved implementation. Handwritten OCaml handles parsing, conversion at the
interface, and presentation. Domain operations, control-flow construction,
transfers, worklist scheduling, invariant validation, and watermark decisions
belong to the extracted core.

[The Project 3 assignment](project3.pdf) requires implementation and discussion
of results on TA-provided programs, including explanations for inconclusive
results. Its deadline is December 7 in class. The broader
[project instructions](../project.pdf) also require documenting how AI-produced
work was checked.

Success means:

- The analyzer covers every successful execution prefix of the agreed source
  semantics, including initial and final memories.
- Every reported watermark absence follows from a checked Rocq theorem.
- Valid programs produce a list of possible watermark locations. The absence
  result requires a successful analysis with an empty candidate list.
- The computational core extracts without unresolved informative axioms.
- The extracted code builds with the skeleton's OCaml 5.3.0 toolchain.
- Tests and measurements explain correctness, precision, time, and memory.

The executable core is implemented in `src/Project3/Skeleton/` and `src/Project3/Executable/`.
`analyze_checked_sound` proves reachable-state coverage, and
`analyze_absence_sound` proves absence when the checked candidate list is empty.
Both are closed under the global context. This claim is about the formal AST
semantics; the source parser, bridge, extraction, and runtime remain within the
trust boundary described in Section 9.3.

Rocq sources are separated by dependency: `src/Common/` contains reusable
constructive arithmetic from Project 2, `src/Project12/` contains the old
specifications/framework/proofs, and `src/Project3/` contains the new model and
analyzer. Project 3 imports Common and has no Project12 dependency. Classical
abstraction and legacy source-language operators remain in Project12; they are
not required to build or extract Watercheck. Project 1/2 reuse the same Common
definitions. The `coqdep` closure check, separate build/audit targets, and an
isolated extraction test enforce this boundary; see the evaluation report.

Delivered implementation choices:

- Standard-library AVL maps store cells, relations, and invariant states. Native
  strings are retained as keys; identifier interning and canonical-pair storage
  are deferred optimizations. There are two scalar descriptors for each ordered
  variable pair, including self-pairs, plus each variable's numeric descriptor.
- Residue lists are deduplicated. Adaptive widening preserves acyclic unions
  and stable components. On detected dependency cycles, growing components
  widen using a configurable size ceiling and repeated-growth delay. Products
  above 4096 input pairs conservatively become full residue sets, keeping their
  interval/congruence information.
  Bounded intervals of width at most 256 support finite residue reduction.
  The temporary Cartesian product is bounded by the cap; streaming arithmetic
  and bitsets remain optional improvements.
- Direct copies preserve relational templates; identical-variable addition,
  subtraction, and comparisons have exact rules. Other expressions use proved
  structural transfers. General affine normalization/substitution is a precision
  extension; unsupported correlations are conservatively recomputed or forgotten.
  Independent reads are never identified. Faulting steps have no successor,
  while their already reached prefix states remain covered.
- F1–F4 filters are implemented, including guarded relational projection,
  interval/congruence alignment, backward arithmetic under a proved no-overflow
  test, and separately normalized alias branches before joining.
- A well-founded stabilization rank terminates the queued solver without fuel.
  Delayed threshold widening uses source constants and word bounds, with a
  direct proof of strict rank decrease. The worklist result is proved to satisfy
  the independent checker, which enumerates every CFG point. Interval/residue narrowing
  is proved reductive, preserves reachable states directly, and stabilizes by a
  finite structural measure. Neither phase uses fuel or rejects computed invariants.
- `make watercheck`, `make watercheck-check`, `make watercheck-benchmark`, and
  `make watercheck-package` provide regeneration, validation, evaluation, and a
  standalone OCaml source archive. No Menhir package version constraint was added.

The available four supplied programs, semantic/certificate regressions, and
native benchmarks have been evaluated. No additional TA suite has been supplied;
the evaluation report does not claim results for unavailable programs.

## 2. Starting point

| Existing component | Reuse and required work |
| --- | --- |
| [`src/Project12/Foundations/`](../../src/Project12/Foundations/) | Keep predicate sets, orders, and mathematical fixed points as specification tools. |
| [`src/Project12/Language/`](../../src/Project12/Language/) | Reference language and collecting semantics; add a model matching the skeleton before transferring its claims. |
| [`src/Project12/Abstract/TransitionSound.v`](../../src/Project12/Abstract/TransitionSound.v) | Reuse the invariant-closure proof pattern. Its current theorem is specialized to total integer memories. |
| [`src/Common/Numeric.v`](../../src/Common/Numeric.v) | Interval/congruence arithmetic and constructive soundness lemmas factored out of the old Project 2 module. |
| [`src/Project12/Watermark/Operators.v`](../../src/Project12/Watermark/Operators.v) | Reference for affine evaluation, assignments, filters, and pointer operations. Adapt to tags, undefined cells, and wrapping arithmetic. |
| [`src/Project12/Watermark/Domain.v`](../../src/Project12/Watermark/Domain.v) | Reference for P1/P2 exclusion and `checked_invariant_absence`. |
| [`watercheck/lib/`](../../watercheck/lib/) | Preserve the parser and surface syntax; replace the analysis TODOs with calls to the extracted core. |
| [`watercheck/examples/`](../../watercheck/examples/) | Four initial smoke tests; additional cases and the TA suite are still needed. |

Build setup is complete: `watercheck/_opam` contains OCaml 5.3.0, Dune 3.24.1,
and Menhir 20260209. The skeleton builds, its four concrete examples produce
the expected final memories, and example 4 supports `-pp -tab`. The existing
Rocq switch uses Rocq 9.0.1 and OCaml 5.4.1.

Two extraction probes establish a starting point:

- Scalar operations (`scalar_case`, `sjoin`, `sadd`, and `smul`) extracted and
  compiled under OCaml 5.3.0. Join exclusion of 123 for `{122,124}` and singleton
  recognition of 7 passed after extraction.
- A larger transfer extraction pulled the classical `residues_alpha` operation
  out of the same residue module as executable operations. The output contained
  `AXIOM TO BE REALIZED` for `constructive_indefinite_description` and failed at
  runtime. A small inline directive did not remove this dependency. Separate
  executable modules from specification-only definitions before integration.

These probes check extraction feasibility; they do not establish soundness of
a complete analyzer or measure its performance.

## 3. Semantic contract

### 3.1 Match the skeleton explicitly

Use the supplied skeleton as the implementation compatibility target. Preserve
the existing Project 1/2 model as a reference while adding a skeleton-matching
model. Prove correspondence where possible; do not silently equate the models.

| Topic | Planned meaning |
| --- | --- |
| Values | Tagged integers and symbolic locations: `Int n` or `Loc x`. |
| Memory | Finite partial mapping from variable names to values, initially empty. |
| Integer operators | Signed machine-integer addition, subtraction, multiplication, and negation, with wrapping. |
| Comparisons | Primitive comparisons requiring two integers, evaluating each operand once, and returning integer 0 or 1; wrong tags are faults. |
| Input | Each `readInt` occurrence independently chooses an integer in `[124, 260523]` inclusive. Both supported word widths represent the full range. Out-of-range or invalid external input is an execution failure. |
| Pointer reads/writes | Require a location-valued pointer; missing cells and wrong tags are faults. |
| Conditions | Integer zero is false; every other integer is true; locations are faults. |
| Repeat | A normal entry point enters the body; a separate ghost point performs the post-body test. |
| Computed goto | Dispatch to a valid normal label, otherwise a valid ghost label, otherwise `End`; preserve the skeleton's priority. |
| Program points | Before commands, at ghost tests, and at termination. Sequence nodes also have labels. |

The current Rocq model differs in several of these respects: memories are total
`Z -> Z`, pointers are integer addresses, arithmetic is unbounded, repeat has
one owned test label, and an invalid jump has no successor. Those differences
must appear in the migration proofs and tests.

In particular, the current equality/inequality abbreviations duplicate their
operands. They are unsuitable as exact translations of the skeleton's primitive
comparisons when an operand contains `readInt`. Derived comparisons involving
`b + 1` also require reconsideration under overflow.

### 3.2 Integers and overflow

Parameterize source integer semantics by a signed word width `w`. For the current
64-bit OCaml environment, `Sys.int_size = 63` and the signed range is
`[-2^62, 2^62 - 1]`. Define in Rocq:

```text
WordRange(w) = [-2^(w-1), 2^(w-1)-1]
wrap_w(z)    = ((z + 2^(w-1)) mod 2^w) - 2^(w-1)
```

Represent source integer values in the semantics by bounded `Z` values.
Arithmetic applies `wrap_w` at the same points as the skeleton. The adapter
checks the supported runtime width and converts literals exactly. Program
validation checks width and integer bounds; the theorem quantifies over valid
configurations. Unsupported configurations return an explicit error.

Abstract arithmetic uses mathematical integers, with bounds and congruences
large enough to describe source values and mathematical template values. Its
OCaml implementation can use Zarith. This separates target overflow from
overflow in the analyzer's own calculations.

For source arithmetic, first compute a sound mathematical result. If its
interval proves that wrapping cannot occur, retain the existing numeric result.
Otherwise apply a proved wrap abstraction. A sound first implementation can
return the full source integer range, all residues, and unconstrained congruence
for that result. More precise wrap handling is a later improvement.

Do not retain pre-wrap congruences or residues without a proof: subtracting a
multiple of `2^w` can change residues modulo 109 and 2389.

If course clarification establishes that D uses mathematical integers despite
the reference interpreter's machine arithmetic, record that decision and select
a mathematical-integer profile explicitly. Until then, the planned profile is
the skeleton-compatible machine-integer semantics. No absence claim about the
skeleton may rely only on a no-overflow assumption that was never established.

### 3.3 Watermark properties

At each reachable memory, inspect only initialized integer-valued variables.
Symbolic locations and undefined cells do not satisfy numeric watermarks.

```text
P1(m) := exists x n, m[x] = Int n and euclidean_mod(n, 260401) = 123

P2(m) := exists distinct x y and integers n k,
         m[x] = Int n and m[y] = Int k and n + k = 123
```

The addition in P2 is mathematical addition of the stored signed values. It is
separate from evaluation of a source-language addition expression, which wraps.
Confirm this interpretation against any TA output specification before fixing
the submission format. Use Euclidean modulo for negative integers rather than
OCaml's signed remainder operation.

Include the empty entry memory, every reachable intermediate program point,
ghost tests, and `End`. Count states before an execution fault as reachable.
Faults do not retroactively remove earlier states. Watermark absence is a claim
about these prefixes, not a proof of termination, fault freedom, or ownership.

## 4. Architecture and implementation boundaries

```text
OCaml parser and existing labeler
               |
     small OCaml AST conversion
               |
     extracted validation and indexing
               |
       extracted CFG construction
               |
       extracted candidate solver
               |
    extracted invariant and watermark checks
               |
       typed analysis result
               |
       OCaml presentation
```

The OCaml conversion performs structural conversion, exact integer conversion,
and name conversion. Semantic decisions and metadata construction belong in
Gallina. Validate labels, bounds, and program structure after conversion; checks
reduce assumptions about malformed input but do not prove that the parser or
adapter preserved the source program's meaning.

Implemented modules:

| Location | Responsibility |
| --- | --- |
| `src/Project3/Skeleton/Syntax.v` | Skeleton-shaped syntax, primitive operators, tagged points, finite variable support, and program validation. |
| `src/Project3/Skeleton/Semantics.v` | Partial tagged memory, word operations, input relation, faults, steps, and inductive reachability. |
| `src/Project3/Skeleton/ControlFlow.v` | Executable CFG construction and dispatch; prove coverage of every concrete step. |
| `src/Project3/Executable/Scalar.v` | Reused or adapted computable interval/congruence operations with no classical runtime dependency. |
| `src/Project3/Executable/Cells.v` | Partial tagged abstract cells and AVL maps. Residue normalization and capped operations live in `Scalar.v`, reusing `src/Common/Residues.v`. |
| `src/Project3/Executable/Memory.v` | Finite abstract cells, conditional relational templates, joins, inclusion tests, and widening. |
| `src/Project3/Executable/Expression.v` | Forward abstract source-expression evaluation with safe identical-variable rules. |
| `src/Project3/Executable/Filter.v`, `Backward.v` | Constant/pair filters, product reduction, backward expression constraints, and soundness/reductiveness proofs. |
| `src/Project3/Executable/Transfer.v` | Statement transfers, using the expression and filter modules. |
| `src/Project3/Executable/Stabilization.v` | Descriptor ranks and well-founded order lemmas. |
| `src/Project3/Executable/DomainLaws.v`, `WideningLaws.v`, `DomainClosure.v` | Order laws, actual widening progress, and domain/transfer representation preservation. |
| `src/Project3/Executable/Solver.v`, `SolverCorrect.v` | Worklist iteration with proved stabilization and direct invariant correctness. |
| `src/Project3/Executable/Narrowing.v` | Interval/residue narrowing, sandwich/descent laws, structural stabilization, and reachable-state coverage. |
| `src/Project3/Executable/NarrowingWorklist.v` | Indexed descending worklist, local change detection, queue invariants, and soundness/stabilization proofs. |
| `src/Project3/Executable/Check.v` | Boolean program/invariant checks and their soundness proofs. |
| `src/Project3/Executable/Watermarks.v` | P1/P2 exclusion, candidate enumeration, and result classification. |
| `src/Project3/Executable/Soundness.v` | Composition from accepted results to concrete reachability and absence theorems. |
| `extraction/ExtractWatercheck.v` | Narrow extraction roots and audited representation mappings. |
| `watercheck/verified_core/` | Generated OCaml and its Dune library declaration. |
| `watercheck/lib/verified_bridge.ml` | Conversion between skeleton syntax and the extracted interface. |

Keep the first extraction entry outside `src/` so the existing Makefile's
automatic proof-source discovery does not accidentally run code generation as
a side effect of compiling every theory.

The executable implementation is Gallina. The generated analyzer is never
optimized by manually editing its OCaml output. Move improvements into the
Gallina implementation, prove the relevant properties, and regenerate.

Each Project 3 definition/proof file groups definitions before lemmas and
theorems. Construction proofs required by executable definitions remain attached
to them; the assumptions-audit file contains only audit commands.

## 5. Abstract domain and efficient representations

### 5.1 Keep the Project 2 information

Retain:

- Independent residue sets modulo 109 and 2389 for integer-valued variables.
- Interval/congruence descriptors for individual variables.
- Interval/congruence descriptors for each unordered pair's mathematical sum
  and canonical difference.
- Affine normalization and relational assignment updates where justified.

Add the information required by the skeleton:

- An explicit unreachable-memory constructor.
- Per-cell possibility of being undefined.
- An integer component and a finite points-to component.

A conceptual abstract cell is `(may_undef, integer_part, location_set)`. Its
concretization can contain `None`, `Some (Int n)`, and `Some (Loc x)` independently.
A reachable empty memory is distinct from unreachable memory. At entry every
tracked cell is definitely undefined; numeric watermark checks are vacuous.
An empty integer component does not make a cell impossible when undefined or
location values remain possible.

Template constraints apply conditionally: a constraint on `x+y` constrains
memories in which both cells contain integers. It says nothing about a memory
where either cell is undefined or location-valued. Define this concretization
before implementing joins. A join of paths with different tags or initialization
states must not accidentally discard either path.

### 5.2 Concrete executable choices

Use a verified finite-map implementation from the standard library as the first
memory/state representation. The baseline keeps string keys and tagged integer
point keys, and initializes ordered pairs once. Interning, canonical-pair storage,
and an index of affected templates are later optimizations. The current transfer
preserves unaffected descriptors while mapping over relation entries.

Collect assignment targets, variable occurrences, dereference bases, and every
address literal's target into the variable universe. The baseline's concretization
covers **all** variable names: missing cells mean undefined, and
`integer_binding` proves that any concrete initialized integer at a covered point
has a stored abstract binding. Thus watermark coverage does not rely on a separate
finite-support assumption or an unproved name-interning correspondence.

Use residue sets with explicit empty and full cases. The baseline deduplicates
lists after construction and joins; its conservative product cap bounds temporary
pair allocation. Streaming union/insertion can replace this implementation if
profiling justifies the additional proof work. Repeated joins do not accumulate
duplicate residues.

If profiling identifies residue operations as a bottleneck, refine this module
to bounded bitsets and prove its decoding relation. Native-word representations
for residues or identifiers require bounds proofs; arbitrary `Z` must not simply
be mapped to machine `int`.

Use an abstract memory represented by finite data, rather than layers of
functions closing over previous memories. Compute affected descriptors once
per update and retain unchanged map entries by structural sharing. Normalize
descriptors sufficiently that semantic stabilization is detectable without
unbounded representation growth.

The canonical design needs `v^2` descriptors. The baseline stores `2*v^2` pair
descriptors plus `v` numeric descriptors for `v` variables. For `p`
program points, dense invariant storage therefore has a `p * v^2` descriptor
cost, before accounting for descriptor sizes. Sparse maps and sharing can reduce
actual use, but the domain's worst-case relational cost remains quadratic.

### 5.3 Representation proof obligations

For each representation, define a decoding/concretization relation and prove:

1. Well-formed empty, full, constant, and initial states.
2. Preservation of well-formedness by every operation.
3. Sound membership and inclusion decisions.
4. Join covers both operands; widening covers the old state and the new
   contribution.
5. Finite-map defaults have the intended meaning, separately for missing
   program points, cells, and templates.
6. Encodings of identifiers and canonical pairs preserve lookup and meaning.

Inclusion-test soundness is mandatory. Completeness is desirable for convergence
and performance; an incomplete test may reject a valid candidate, but it must
never accept an invalid inclusion.

## 6. Expression and command transfers

### 6.1 Expressions

Evaluate primitive comparisons directly, preserving single evaluation of each
operand. Arithmetic uses the source word semantics from Section 3. Abstract
location values never enter integer arithmetic.

The baseline uses structural evaluation plus identical-variable rules and exact
copies. A later general affine normalizer must use separate atoms for independent
input occurrences. Variable cancellation requires the appropriate numeric meaning;
unrelated reads cannot be identified. The current analyzer makes no fault-freedom
claim and never erases already reached states because a later operation faults.

Distinguish two evaluators:

- Source expression evaluation, including machine wrapping and tag checks.
- Mathematical template evaluation over stored signed integer values.

For example, `x+y` as a relational template is an unbounded mathematical sum,
even when evaluating the source expression `x+y` would overflow. Plain AST
substitution through a wrapping source operator is not a sufficient
implementation of template assignment.

The first relational assignment implementation uses exact copy/constant
rules. Affine substitution on paths where no overflow is proved is a later
precision extension. Currently it conservatively recomputes affected templates from the
post-assignment value and the other cells, or forget those constraints. Preserve
unaffected templates. Prove the resulting transfer against concrete assignment,
including mixed tags and undefined values.

Attempt normalization before evaluating the structural fallback. The current
`eval_normalized ... fallback` shape eagerly computes that fallback after
extraction to strict OCaml. Use an explicit branch or a thunk and prove the new
definition correct.

### 6.2 Statements and control flow

| Statement | Required transfer behavior |
| --- | --- |
| Direct assignment | Strongly update the target cell and all affected templates; retain unrelated facts. |
| Indirect assignment | Enumerate possible symbolic locations. Join the results of strong updates for each feasible target; a weak-update implementation needs an equivalent soundness argument. |
| Dereference | Join values of feasible target cells; preserve possible missing-cell and tag faults as diagnostics. |
| Sequence and repeat entry | Identity memory transfer to the structural successor. |
| Conditional and ghost test | Apply sound true/false filters, then follow the corresponding edge. |
| Computed goto | Cover every feasible dispatch target, including ghost labels and possible out-of-range termination. |
| End | No outgoing execution step; retain the final memory for watermark checks. |

Begin with the existing infeasible-branch elimination behavior, then add the
proved refinements in Section 6.3. Build variable-bound and relational refinement
before evaluating whether optional narrowing is useful.

For computed goto, enumerate the finite set of valid target numbers and test
compatibility soundly. If proving that every target is valid is expensive,
conservatively include `End` for every nonempty integer target component. This
extra edge is sound; omitting possible invalid-target termination is not.

Do not call the handwritten OCaml CFG builder from the verified analyzer. It
can remain a diagnostic reference. The extracted CFG builder and dynamic
successor function must be proved to cover all skeleton-model steps.

### 6.3 Refined abstract filters

Use forward-backward filtering: evaluate a guard's operands forward, constrain
their possible results using the chosen branch, and propagate those constraints
back into the abstract memory. Implement the filters in Gallina and extract
them with the rest of the analyzer.

`Expression.v` depends on the memory/domain modules; `Filter.v` depends on
`Expression.v`; statement transfers depend on both. Keep this dependency order
so the evaluator and filters do not import each other cyclically.

#### Contract and truth values

For abstract memory `a`, guard `e`, and branch `b`, require:

```text
Assume(e, b, a) :=
  { m in gamma(a) | exists integer z,
      source_eval(m, e, Int z) and truth(b, z) }

Assume(e, b, a) subset gamma(filter(e, b, a)) subset gamma(a)
```

The first inclusion is soundness: every memory that can take the branch must
remain represented. The second is reductiveness: filtering adds constraints.
Prove well-formedness preservation as well; monotonicity is a useful additional
property for iteration and caching. The final invariant checker relies on the
soundness of its local filters and cannot repair an unsound filter rule.

The existential condition matters for nondeterministic input. Filtering keeps
a memory if some evaluation of that guard can select the branch. Each input
occurrence has its own abstract expression node; do not equate distinct reads
through syntactic caching or reuse a chosen input value at a later occurrence.

For a general integer guard, the true branch means nonzero, not necessarily 1.
Only comparison expressions are known to produce 0 or 1. A successful comparison
also establishes that its operands evaluated to initialized integers. Remove
wrong-tag and undefined alternatives from the relevant cells where justified by
evaluation; retain fault information separately and preserve earlier reachable
states.

#### F1: comparisons with constants

For a direct integer variable and constant, intersect its interval with:

| Guard | True branch constraint | False branch constraint |
| --- | --- | --- |
| `x < c` | `x <= c-1` | `x >= c` |
| `x <= c` | `x <= c` | `x >= c+1` |
| `x > c` | `x >= c+1` | `x <= c` |
| `x >= c` | `x >= c` | `x <= c-1` |
| `x = c` | `x = c` | Exclude `c` where representable. |
| `x <> c` | Exclude `c` where representable. | `x = c` |

Compute `c-1` and `c+1` in mathematical integers and intersect with the source
word range. This handles minimum/maximum integer constants without overflow
inside the filter.

Equality updates the integer interval, congruence, and both residue components
consistently. A contradiction makes the branch unreachable. Disequality can
remove an interval endpoint or reject a singleton, but a hole in the interior
of an interval generally requires keeping its hull or splitting and joining.

In particular, `x <> 123` does not justify deleting the residue class of 123
modulo 260401, nor either corresponding factor residue. The allowed value
260524 is a counterexample to that rule.

#### F2: variable comparisons and relational templates

For `x < y`, intersect the mathematical difference descriptor with
`[-infinity,-1]` on the true branch and `[0,+infinity]` on the false branch.
For `x = y`, intersect it with the singleton 0 on the true branch. Handle the
canonical pair orientation explicitly, and handle self-comparisons separately.

Given current intervals `I_x = [l_x,u_x]` and `I_y = [l_y,u_y]`, the true branch
of `x < y` also permits:

```text
I_x := I_x meet [-infinity, u_y-1]
I_y := I_y meet [l_x+1, +infinity]
```

Both bounds use the prior intervals; sequential propagation through an already
sound refinement is also valid. Other primitive comparisons have corresponding
rules. On these successful branches both variables are definitely integers.

The difference here is an unbounded mathematical template over stored signed
values. Do not implement this rule by evaluating the potentially wrapping
source subtraction `x-y` and comparing its result with zero.

#### F3: reduce the product and propagate template information

After adding a constraint, propagate consequences among components:

- Align interval endpoints with the congruence. For example,
  `x in [0,10]` and `x congruent to 1 modulo 2` refine the interval to `[1,9]`.
- Propagate a singleton through interval, congruence, and residues. In
  particular, `x = 123` yields residues `{14}` modulo 109 and `{123}` modulo 2389.
- Remove residues only when an executable arithmetic consistency test proves
  that they have no support in the other constraints. Finite residue enumeration
  is available; enumeration of every value in the source integer range is not
  an acceptable implementation. A bounded exact-enumeration optimization for
  small intervals must fall back conservatively when its budget is exceeded.
- Project mathematical template bounds back onto variables. If `x+y in J`, use
  `I_x meet (J-I_y)` and `I_y meet (J-I_x)`; for a difference template, use the
  corresponding addition/subtraction rules. For example, mathematical
  `x+y = 100` and `y in [20,30]` imply `x in [70,80]`.

Pair-to-variable propagation requires that both participating cells are
definitely integers, or that tag cases are split and joined. A conditional
template constraint cannot restrict a memory in which one operand is a location
or undefined. Likewise, an empty numeric component alone does not imply that a
mixed-tag cell, or the whole memory, is unreachable.

Each reduction must preserve every concrete memory represented before that
reduction. Use the precomputed dependency information to revisit affected cells
and templates, with a small configurable budget. Stopping this local refinement
early is sound and does not itself require an `Unknown` analysis result.

#### F4: backward arithmetic and alias-sensitive reads

Add backward operations for negation, addition, subtraction, and multiplication
by a known constant. For non-wrapping addition, forward operand intervals `I_1`
and `I_2`, and desired result interval `J`, propagate:

```text
I_1 := I_1 meet (J-I_2)
I_2 := I_2 meet (J-I_1)
```

Propagate the new operand constraints recursively, preserving independent input
occurrences. Reuse affine normalization when its source-arithmetic meaning is
proved. For nonlinear operations without a proved inverse abstraction, retain
the baseline sound filtering result.

Require a proved no-overflow condition before applying ordinary mathematical
inverse rules to wrapping source arithmetic. For example, `x+1 <= 100` does not
unconditionally imply `x <= 99`. Similarly, source `x+y = 123` establishes a
condition on the wrapped sum, not necessarily the mathematical template sum.
A later word-aware rule can encode congruence modulo `2^w`; the first version
can conservatively skip unsupported backward propagation.

For `*p < c`, a singleton points-to target allows refinement of that target.
For several possible targets, split by the selected alias, refine the pointer
and accessed cell within each case, then join surviving cases. Never constrain
all possible target cells simultaneously. For example, with `x = 20`, `y = 5`,
and `p` possibly `&x` or `&y`, the true branch of `*p < 10` retains the `p = &y`
case with `x` still 20.

#### Implementation order

Keep the existing infeasibility check as F0. Prove and integrate F1, then F2,
then the initial F3 reductions as individually reviewable changes. Add F4 after
these work end to end. Use the same filters for conditionals, ghost tests, and
applicable computed-goto target equalities. A precision improvement must keep
the semantic contract and the final checker intact.

## 7. Total worklist analysis and narrowing

### 7.1 Ascending worklist

The Gallina solver runs until the queue is empty. Entry contains the abstract
empty memory; other points are initially unreachable. For each pending point:

1. Compute abstract successor contributions.
2. Ignore a contribution already included at its destination.
3. During the finite widening delay, join and increment the update count.
4. Thereafter, apply the actual threshold/product widening.
5. Requeue changed destinations, suppressing duplicate queue entries.

`Stabilization.v` defines a lexicographic rank with binary coordinates. Its
components track unreachable states, bottom/singleton descriptor phases,
threshold interval bounds, congruence moduli, missing residues, undefined flags,
and missing pointer targets. `DomainLaws.v`, `WideningLaws.v`, and
`DomainClosure.v` prove the order laws, strict widening progress, and preservation
of finite support and representation validity. `state_widen_decreases` and
`widening_stabilizes` apply to the unmodified widening operator: there is no
runtime rank guard, rank-zero shortcut, or solver fallback. Residue widening
uses dependency history to distinguish cyclic contributions from acyclic merges.
Acyclic residue unions are uncapped. Cyclic growing components use the
`-residue-limit` ceiling (default 32); after `-residue-delay` prior residue-growing
cyclic updates (default 2), further growth saturates to `RAll`. Stable components
are preserved. `-widen-delay` still controls the start of interval/product
widening. Coverage and rank progress are proved for every dynamically chosen
residue ceiling, so all settings preserve soundness and stabilization.

`Solver.v` combines remaining widening delay with these ranks, sums them over
the finite CFG universe, and uses queue length as the final lexicographic
coordinate. Every update strictly decreases the combined point rank; a pop
without updates shortens the queue. `work_order_wf` justifies recursion and
`solve_stabilizes` proves queue exhaustion. No analysis fuel parameter exists.
The concrete test oracle retains its own execution budget for diverging programs.

### 7.2 Direct correctness and independent checker

`SolverCorrect.v` proves queue consistency, monotone growth of the stored
states, entry coverage, and this worklist invariant: every CFG point is either
queued or all its outgoing contributions are covered at their destinations.
A source change requeues that source. Contributions from an unchanged source
remain covered as destination states grow. This proof does not require transfer
monotonicity. Once the queue is empty, `solve_correct` proves
`check_invariant ... (current (solve ...)) = true`.

The independent Gallina checker verifies entry coverage and every abstract
successor obligation by enumerating the CFG itself. Its soundness theorem gives
coverage of concrete reachability. It remains available for diagnostics, tests,
and benchmarks. Production analysis needs no runtime acceptance/rejection test:
correctness of its solver result is proved for all scoped programs.

### 7.3 Result interface

The formal result type has only these cases:

```text
AnalysisResult := Unknown(InvalidProgram)
                | Checked(invariant, candidates, statistics)
Candidate := P1Candidate(point, variable)
           | P2Candidate(point, variable, distinct_variable)
```

`analyze_valid_total` proves every valid program returns `Checked`.
`analyze_unknown_iff_invalid` characterizes `Unknown` exactly by failed input
validation. There is no `InvariantRejected` or convergence-failure constructor.
The skeleton's `Analyzer.watermarks` interface projects the candidates to
`(Cmd.lbl * Loc.t) list`. It emits one entry per P1 location and both locations
of each P2 pair, then sorts and deduplicates the entries. The CLI prints the
list as `(label, location)` tuples separated by `; `, with `end` for the final
point. An empty result prints a blank line. Invalid programs exit with an error.

### 7.4 Proper interval and residue narrowing

By default, the analyzer narrows when the widening result has a candidate.
`-narrow` always narrows and `-no-narrow` skips narrowing. Narrowing runs to
stabilization without a numeric round limit.
`Narrowing.v` defines standard interval narrowing: replace an infinite endpoint
by the corresponding incoming bound; keep a finite endpoint fixed; normalize
inconsistent intervals to bottom. Apply this to variable numbers and relational
sum/difference intervals. Independently intersect each variable's two residue
components with their incoming sets. `RAll` can become a finite set, and finite
sets can lose elements; no widening ceiling applies during narrowing. Filter
out-of-range entries and deduplicate when `RAll` becomes finite.
Congruences, locations, and undefinedness remain fixed. Drop point states with
no incoming contribution. `narrow_residue_set_spec` proves exact semantic
intersection; the combined semantic sandwich law and executable reductiveness
are proved.

The incoming state at a point contains initial memory at entry and joins all
predecessor contributions computed from the current map. `NarrowingWorklist.v`
builds a predecessor index once and initially queues all stored points. Changed
points requeue their static dependents, including computed-goto
targets. Conditional and goto predecessors evaluate only the filters contributing
to the requested target. An
aligned map traversal detects local changes; stable points retain their original
memory. Each local update preserves reachable-state coverage directly, using local transfer simulation and the
sandwich law. It does not need a runtime checker guard, and does not assume
monotonicity of all precision heuristics. The narrowed map is not claimed to
satisfy the one-step inductiveness checker. `analyze_widening_inductive` proves
that stronger property for the ascending result; `analyze_checked_sound` proves
reachable-state coverage with narrowing either enabled or disabled.

Termination follows from a finite structural potential: one for each present
point, and one plus the number of infinite endpoints for each nonempty interval.
For each residue component modulo M, add M+1 for `RAll` or the number of distinct
entries for a finite set. `RAll` can become a set of at most M elements, and any
strict finite-set refinement removes an element. `residue_narrowing_stabilizes`
proves this component descent well-founded. Sum the combined potential over
the original finite support. The worklist uses the lexicographic pair of this
potential and queue length: a strict local change decreases the first coordinate,
and a stable pop decreases the second. `narrowing_order_wf`, `narrow_work_loop_empty`,
`narrow_stabilizes`, `narrow_sound`, and `narrow_reductive` prove well-foundedness,
queue exhaustion, stabilization, coverage, and descent. A queue invariant tracks
local stability outside the pending set. The final map is stable under the
reference full-sweep operator in `Narrowing.v`; production does not execute that
operator. Support and measure proofs are erased by extraction; finite support
key lists are built once, without any runtime potential calculation.

Native regressions include a coarse inductive map where a bound and singleton
residues must propagate through nine copies: three sweeps are insufficient,
while the implemented loop recovers both and stabilizes. A bounded loop also
recovers 100 residues after `RAll`, exceeding the widening ceiling of 32, while
retaining all reachable loop-head values. Benchmark narrowing off and on separately;
extra precision does not guarantee an absence result.

## 8. Proof contracts

The following are schematic theorem shapes. Their concrete declarations are in
`Transfer.v`, `Check.v`, and `Soundness.v`. Runtime width and program validity are
discharged by the extracted validation step.

```text
transfer_sound:
  represents(a, m) and concrete_step(P, l, m, l', m')
  implies some abstract contribution (l', a') covers m'

check_invariant_sound:
  validate_program(cfg, P) = true and check_invariant(cfg, P, I) = true
  implies forall l m,
    reachable_from_empty(cfg, P, l, m) -> represents(I[l], m)

analyze_checked_sound:
  analyze(cfg, P) = Checked(I, candidates, stats)
  implies forall l m,
    reachable_from_empty(cfg, P, l, m) -> represents(I[l], m)

analyze_absence_sound:
  analyze(cfg, P) = Checked(I, [], stats)
  implies forall l m,
    reachable_from_empty(cfg, P, l, m) -> not P1(m) and not P2(m)
```

Also prove that candidate enumeration never omits an actual watermark at a
covered point. This connects the printed variable/pair results to the absence
theorem. Prove fault-diagnostic properties separately if the UI makes claims
about fault freedom; watermark soundness alone does not justify them.

For optimized representations, prefer refinement lemmas connecting executable
operations to the mathematical domain, plus soundness. Equality with the current
Project 2 operator is not always appropriate: skeleton semantics differ, and an
improved operator can be sound while being more precise.

## 9. Extraction, build, and trust boundary

### 9.1 Extraction policy

Extract a small public entry point and the data needed at its boundary. Move
classical abstraction and arbitrary joins outside executable modules, including
module aliases that cause them to be emitted. Classical reasoning can remain
in proofs and specification modules.

Use standard mappings for ordinary booleans, lists, and suitable string/integer
representations. Use Zarith for unbounded abstract calculations after validating
the selected extraction mapping. Treat native arithmetic mappings as part of
the stated trust boundary; custom OCaml snippets are not verified merely because
an extraction directive names them.

Check generated code for unresolved informative-axiom placeholders. Inspect
`Obj.magic`, `assert false`, and other generated exceptional cases and account
for their reachability. Such constructs can arise from extraction itself, so a
text search alone is not a proof of a problem or its absence. Prefer a first-order
public interface whose data invariants are checked in the extracted core.

Mutable OCaml implementations must not be substituted for persistent Gallina
operations without an adequate correctness argument about aliasing and sharing.

### 9.2 Build orchestration

Add explicit root Makefile targets for proof checking, extraction, and the OCaml
build. These targets are implemented:

```text
make watercheck-extract   # build required .vo files, then generate .ml/.mli
make watercheck          # extraction, then build with watercheck's local switch
make watercheck-check    # proof audit, regeneration, and integration checks
```

The Watercheck targets build/audit Common and Project 3 only, using their own
generated Rocq Makefile. `make project12` / `make audit-project12` preserve the
older formalizations; `make project3` / `make audit-project3` handle the new
analyzer and its proof regressions. `make` / `make audit` cover both groups.
`python3 scripts/rocq_dependencies.py` lists the extraction file closure and
`--check` rejects legacy imports. The generated provenance includes that closure,
and the source archive ships only Common and Project 3 Rocq files.

Run Rocq generation with the Rocq toolchain and compile generated OCaml with
the local OCaml 5.3.0 toolchain. Exchange source files, not `.cmi`, `.cmo`, or
`.cmx` artifacts between the OCaml 5.4.1 and 5.3.0 environments.

Generate a dedicated core library under `watercheck/verified_core/`, and add it
to the skeleton library's dependencies. Preserve the original compiler and
Menhir declarations when adding runtime dependencies. An added Zarith dependency,
if selected, must be documented in `dune-project`, the generated package
definition, and installation instructions. Regenerate `watercheck.opam` through
Dune; do not add a Menhir version constraint solely to prevent metadata changes
between Dune versions.

Generated analyzer sources are build artifacts during development. A clean
checkout must have a documented command that regenerates them before Dune needs
them; ordinary `dune build` should not silently use an unrelated old generated
core. Track the extraction entry, options, build dependencies, and tool versions.
Record source hashes for release provenance and regenerate during validation.

For submission, inspect whether the TA environment has Rocq and Zarith. Package
freshly generated `.ml/.mli` files when needed, alongside their provenance and
the extraction command. A source archive must not rely on this machine's `_opam`
directory or temporary extraction probes.

### 9.3 Meaning of the verification claim

The first claim is soundness of the extracted analyzer core for its formal AST
semantics. Its trust boundary includes:

- Rocq's kernel and the explicitly audited logical assumptions.
- The extraction machinery and representation mappings.
- OCaml's compiler/runtime and selected primitive libraries such as Zarith.
- The parser, labeler, AST conversion, and output wrapper for a claim about the
  user's source text and printed result.

AST validation checks structure; it does not establish parser correctness.
Keep parsing and conversion small, test them differentially, and state the
boundary in the report. Verifying parsing or using a separately verified
extraction pipeline is a possible later extension, outside the first baseline.

Print an absence result only after the extracted entry point returns its checked
classification. Exceptions and resource exhaustion produce CLI failure; `Unknown` means invalid formal input,
never a cached or partially printed absence result.

## 10. Validation and evaluation

### 10.1 Proof validation

- Extend the existing assumptions audit with the new public theorems.
- Run `make` and `make audit`, including independent kernel checking of new
  modules. Preserve the old Project 1/2 regression proofs.
- Introduce no admitted proof or unreviewed axiom. Classify specification-only
  classical assumptions separately from executable dependencies.
- Compile and execute extraction smoke tests with OCaml 5.3.0, including tests
  that exercise transfers rather than scalar arithmetic alone.

### 10.2 Semantic and integration tests

| Area | Required cases |
| --- | --- |
| Existing examples | Examples 1/2 exclude both watermarks. Example 3 can reach P1 with input `260518`. Example 4 can reach P1 for `xp = 260524`. |
| Initialization and tags | Empty entry state, read-before-write, mixed initialized/undefined paths, mixed integer/location paths, missing pointer target. |
| Pointer behavior | Singleton alias, several possible aliases, self-aliasing, pointer overwrite, wrong-tag fault. |
| Expressions | Primitive comparisons with independent reads; `x-x`, `x+x`, repeated `readInt`, and nonlinear expressions. |
| Refined filters | Both branches of all six comparisons, integer extrema, endpoint/interior disequalities, nonzero guards beyond 1, relational orientation/self-comparisons, interval/congruence alignment, mixed-tag templates, and multi-alias dereferences. Retain 260524 under `x <> 123`. |
| Overflow | Source integer extrema, wrapping addition/multiplication/negation, comparison boundaries, and template updates that would be wrong under unbounded source arithmetic. |
| P1 | Exact 123, 260524, negative congruent values, exclusions by either residue component, and joins containing different residues. |
| P2 | Distinct-variable requirement, constants summing to 123, copied integers whose mathematical sum is even, and conditional/mixed-tag templates. |
| Control flow | Both branch outcomes, unreachable branches, nested repeat, first-iteration body entry, ghost-label goto, computed targets, invalid and negative targets, and nonterminating cycles. |
| Certification | Reject known invalid candidates: missing required entry coverage, an unreachable marker at a concretely reachable point, or a successor narrowed to exclude a known execution. Omitted solver edges must not bypass the checker's own closure checks. |
| Result handling | Valid programs print the skeleton's tuple list. Invalid formal input gives `Unknown` in the core and an error in the CLI. |
| Optional narrowing | Verify descent, inclusion stabilization, concrete trace coverage in both modes, and propagation beyond three sweeps. |

Use a small executable concrete semantics in Rocq, parameterized by a finite
input stream and execution fuel, as a differential-testing oracle, and connect
its steps to the formal step relation. Compare final memories and faults with
the unchanged skeleton interpreter on corresponding terminating inputs. Use a
test-only tracing adapter if step-by-step comparison with OCaml is needed, and
check that the Rocq oracle's trace states are included in accepted abstract
invariants. A test trace cannot establish coverage of all inputs; the soundness
proof supplies that guarantee.

Mutation tests of the invariant checker are particularly valuable because they
exercise the independent diagnostic checker on corrupted solver outputs.

### 10.3 Performance

Benchmark native compiled code with parsing, solver work, and diagnostic checking
measured separately. Record:

- Elapsed time, allocation/GC statistics, and peak resident memory.
- Program points, variables, template count, and reachable-point count.
- Worklist pops, updates, queue size, widening applications, filter reductions,
  and narrowing work.
- Residue cardinalities, descriptor sizes, and candidate count.
- Tool versions, machine configuration, integer profile, filter budgets,
  and widening/narrowing settings.

Use the examples, TA cases, long straight-line programs, branch joins, pointer
joins, loops, and dense computed-goto cases. Repeat timing measurements and
separate startup costs from sustained analysis. Compare with handwritten OCaml
only under matching integer semantics, domain, precision settings, and output
requirements. A different widening policy is a precision/performance tradeoff,
not evidence of extraction overhead.

The goal is comparable complexity and measured resource use. No speed or memory
ratio is promised before measurement. Optimize demonstrated bottlenecks through
proved Gallina refinements: canonical residues, finite maps, shared metadata,
cached normalization, and, if justified, bitsets or a refined table backend.

### 10.4 TA result discussion and AI verification record

For each TA program, record its expected or known behavior, checked status,
candidate points/variables/pairs, runtime, peak memory, and a concrete reason for
any inconclusive result. Possible reasons include lost relational information,
coarse alias joins, overflow fallback, widening, or independent residue components. An actual possible watermark should not be described
as a spurious analysis alarm without a separate argument.

Maintain a validation record with the changed component, the AI-assisted step,
the independent check performed, its exact command/tool versions, and its
outcome. Link proof lemmas and failing/passing test cases. Distinguish proved
soundness from testing evidence and performance measurements.

## 11. Milestones and completion gates

Implement in dependency order. Each gate should leave a buildable, reviewable
state; optional optimizations must not delay a sound end-to-end baseline.

| Milestone | Deliverable | Completion gate |
| --- | --- | --- |
| M0: setup | Local OCaml build environment. | Complete: skeleton builds and its concrete examples run. |
| M1: semantic alignment | Skeleton-shaped Rocq language, word arithmetic, partial tagged memory, CFG, validation, and proved oracle. | Complete: boundary/control-flow differential runs pass; word width and P2 meaning are explicit. |
| M2: executable domains | Scalar/residue modules, finite abstract memory, joins, inclusion, and widening. | Complete: soundness proofs pass; extraction has no unrealized informative axiom and builds under OCaml 5.3.0. |
| M3: local analysis | Expression/statement transfers, F1–F4 filters, and local simulation. | Complete baseline: pointer, initialization, comparison, and overflow cases pass; every source step has a proved abstract cover. General affine normalization remains a documented precision extension. |
| M4: checked analyzer | Solver with direct correctness and stabilization proofs, stabilizing narrowing, independent checker, watermark enumeration, and public theorems. | Complete: valid inputs always produce a result; both modes cover reachability; empty candidates imply absence. |
| M5: integrated executable | Generated core, structural bridge, explicit statuses, build and package targets. | Complete: regeneration, native checks, and the unpacked standalone OCaml build pass. |
| M6: evaluation | Available-program results, raw native benchmark data, precision explanations, assumptions/provenance and AI verification record. | Complete for the supplied four examples and synthetic suite; additional TA programs remain dependent on their availability. See `evaluation.md`. |

Given the December 7 deadline, prioritize M1 through M5 over bitsets, SCC-based
widening, narrowing, parser verification, or a second extraction toolchain. Use
conservative transfers where precision work would endanger completion, and
explain the resulting inconclusive cases in M6. Conservative choices must be
proved sound and must preserve useful coverage of the assigned tests.

## 12. Main risks and pending decisions

| Risk or decision | Planned treatment |
| --- | --- |
| D's intended integers differ from the skeleton's runtime arithmetic. | Confirm the course interpretation early; default to the skeleton-compatible profile and keep the theorem's scope explicit. |
| P2 or the required output format has a TA-specific interpretation. | Check supplied test instructions before freezing the property and CLI result format. |
| Semantic alignment requires more proof work than expected. | Preserve the old model; reuse numeric lemmas and the invariant proof pattern through a separate, explicit bridge. |
| Executable extraction still includes classical definitions. | Move specification-only computations out of runtime modules and test the full extraction boundary early. |
| Functional representations retain history or allocate excessively. | Use finite data, canonicalization, shared metadata, and profiling; refine implementations in Gallina. |
| Widening makes many cases inconclusive. | Report explicit reasons; tune after the certified baseline, without accepting partial invariants. |
| Word wrapping destroys useful numeric relationships. | Prove no-overflow fast paths and retain unaffected constraints; add precise wrap handling only as a proved improvement. |
| An optimization introduces trusted handwritten semantic code. | Keep it in Gallina or explicitly account for and justify the added trust boundary. |
| Generated code is stale or submission dependencies are unavailable. | Regenerate during checks and packaging; record provenance and test the submission build path. |

M0–M5 are complete for the documented baseline. M6 is complete for the available
four programs and synthetic suite; additional TA programs can be evaluated with
the same commands when supplied. Remaining optional optimizations and precision
limits are listed at the beginning of this document and in the evaluation report.

## References

- [Project 3 assignment](project3.pdf).
- [Overall project and language description](../project.pdf).
- [Project 2 design and precision discussion](../project2/project2_solution.tex).
- [Existing invariant soundness proof](../../src/Project12/Abstract/TransitionSound.v).
- [Existing watermark absence proof](../../src/Project12/Watermark/Domain.v).
- [Skeleton syntax](../../watercheck/lib/syntax.ml) and
  [concrete interpreter](../../watercheck/lib/analyzer.ml).
- [Rocq 9.0 extraction manual](https://rocq-prover.org/doc/V9.0.0/refman/addendum/extraction.html),
  including representation mappings and the treatment of informative axioms.
- [Forward-backward interval filtering lecture notes](https://davidpichardie.github.io/teaching/M2/SOS/SOS-lecture-05-intervals-galois.pdf).
- [Cousot and Cousot on widening and narrowing](https://www.di.ens.fr/~cousot/COUSOTpapers/PLILP92.shtml).
