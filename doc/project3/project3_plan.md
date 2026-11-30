# Project 3: a verified Watercheck executable

Date: 2026-11-30. Status: proposed implementation plan.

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
- Fuel exhaustion, malformed input, validation failure, and runtime failure
  cannot be presented as watermark absence.
- The computational core extracts without unresolved informative axioms.
- The extracted code builds with the skeleton's OCaml 5.3.0 toolchain.
- Tests and measurements explain correctness, precision, time, and memory.

This plan does not claim that the current formalization already verifies the
OCaml skeleton. Semantic alignment and the executable soundness theorem are
implementation work.

## 2. Starting point

| Existing component | Reuse and required work |
| --- | --- |
| [`src/Foundations/`](../../src/Foundations/) | Keep predicate sets, orders, and mathematical fixed points as specification tools. |
| [`src/Language/`](../../src/Language/) | Reference language and collecting semantics; add a model matching the skeleton before transferring its claims. |
| [`src/Abstract/TransitionSound.v`](../../src/Abstract/TransitionSound.v) | Reuse the invariant-closure proof pattern. Its current theorem is specialized to total integer memories. |
| [`src/Watermark/Numeric.v`](../../src/Watermark/Numeric.v) | Reuse interval/congruence arithmetic and soundness lemmas where their hypotheses and integer meanings apply. |
| [`src/Watermark/Operators.v`](../../src/Watermark/Operators.v) | Reference for affine evaluation, assignments, filters, and pointer operations. Adapt to tags, undefined cells, and wrapping arithmetic. |
| [`src/Watermark/Domain.v`](../../src/Watermark/Domain.v) | Reference for P1/P2 exclusion and `checked_invariant_absence`. |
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
| Input | Each `readInt` occurrence independently chooses any representable signed integer. Invalid external input is an execution failure. |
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

Proposed modules, with names subject to adjustment during implementation:

| Location | Responsibility |
| --- | --- |
| `src/Skeleton/Syntax.v` | Skeleton-shaped syntax, primitive operators, tagged points, finite variable support, and program validation. |
| `src/Skeleton/Semantics.v` | Partial tagged memory, word operations, input relation, faults, steps, and inductive reachability. |
| `src/Skeleton/ControlFlow.v` | Executable CFG construction and dispatch; prove coverage of every concrete step. |
| `src/Executable/Scalar.v` | Reused or adapted computable interval/congruence operations with no classical runtime dependency. |
| `src/Executable/Residues.v` | Canonical finite residue operations and representation invariants. |
| `src/Executable/Memory.v` | Finite abstract cells, conditional relational templates, joins, inclusion tests, and widening. |
| `src/Executable/Expression.v` | Forward abstract source-expression evaluation and mathematical affine/template evaluation. |
| `src/Executable/Filter.v` | Backward expression constraints, true/false filters, and their soundness proofs. |
| `src/Executable/Transfer.v` | Statement transfers, using the expression and filter modules. |
| `src/Executable/Solver.v` | Total, fuel-bounded worklist candidate generation. |
| `src/Executable/Check.v` | Boolean program/invariant checks and their soundness proofs. |
| `src/Executable/Watermarks.v` | P1/P2 exclusion, candidate enumeration, and result classification. |
| `src/Executable/Soundness.v` | Composition from accepted results to concrete reachability and absence theorems. |
| `extraction/ExtractWatercheck.v` | Narrow extraction roots and audited representation mappings. |
| `watercheck/verified_core/` | Generated OCaml and its Dune library declaration. |
| `watercheck/lib/verified_bridge.ml` | Conversion between skeleton syntax and the extracted interface. |

Keep the first extraction entry outside `src/` so the existing Makefile's
automatic proof-source discovery does not accidentally run code generation as
a side effect of compiling every theory.

The executable implementation is Gallina. The generated analyzer is never
optimized by manually editing its OCaml output. Move improvements into the
Gallina implementation, prove the relevant properties, and regenerate.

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
memory/state representation. Intern variable names and program points into
compact identifiers in Gallina, retaining a source-name table for output.
Canonicalize pairs once. Precompute variable support, points, templates, and
which templates each assignment can affect.

Collect assignment targets, variable occurrences, dereference bases, and every
address literal's target into the variable universe. Prove that execution from
empty memory cannot initialize a cell outside this universe: locations originate
in program address literals, and integer input cannot manufacture a location.
This support lemma justifies finite memory and points-to representations and
ensures that watermark checks cover every initialized variable.

Use canonical residue sets with explicit empty and full cases. Sorted unique
lists are an acceptable first representation because their cardinalities are
bounded by their moduli. Normalize after construction and use streaming
insertion/union during arithmetic, so products do not first allocate a list of
every operand pair. Repeated joins must not accumulate duplicate residues.
The existing `xs ++ ys` representation is a specification/reference operation,
not the intended final executable union.

If profiling identifies residue operations as a bottleneck, refine this module
to bounded bitsets and prove its decoding relation. Native-word representations
for residues or identifiers require bounds proofs; arbitrary `Z` must not simply
be mapped to machine `int`.

Use an abstract memory represented by finite data, rather than layers of
functions closing over previous memories. Compute affected descriptors once
per update and retain unchanged map entries by structural sharing. Normalize
descriptors sufficiently that semantic stabilization is detectable without
unbounded representation growth.

With `v` variables, the full template set contains `v^2` descriptors. For `p`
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

Normalize affine expressions with separate atoms for independent input
occurrences. Variable cancellation is permitted with the required numeric
meaning; unrelated reads cannot be identified. Track possible faults separately
from successful value results, and never use a fault to erase already-reached
states.

Distinguish two evaluators:

- Source expression evaluation, including machine wrapping and tag checks.
- Mathematical template evaluation over stored signed integer values.

For example, `x+y` as a relational template is an unbounded mathematical sum,
even when evaluating the source expression `x+y` would overflow. Plain AST
substitution through a wrapping source operator is not a sufficient
implementation of template assignment.

The first relational assignment implementation should use exact copy/constant
rules and affine substitution on paths where no overflow is proved. Where that
proof is unavailable, conservatively recompute affected templates from the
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

## 7. Candidate solver and certification

### 7.1 Total candidate generation

Implement a worklist in Gallina with explicit fuel. Store one abstract memory
per point, initialize entry with the abstract empty memory, and initialize other
points to unreachable. For each pending point:

1. Compute abstract successor contributions.
2. Join each contribution into its destination.
3. Apply the widening policy where appropriate.
4. Requeue destinations whose abstract states increased.

Use a queue with duplicate suppression. A two-list queue plus a finite pending
set is a simple first implementation. Count worklist pops as fuel consumption,
so a positive amount of candidate work consumes fuel even when no state changes.
Use finite iteration inside each pop.

Represent fuel, identifiers, and large statistics counters with binary numbers
or a bounded representation with justified bounds. Avoid allocating a unary
`nat` proportional to the requested fuel. Termination proofs can use a natural
measure in `Prop` without making that unary measure runtime data.

Start with delayed interval widening at every destination after a documented
number of increases. This covers cycles introduced by arbitrary gotos without
requiring an SCC implementation in the first release. Residue and points-to
components use finite joins; congruence components use sound joins. Improve the
widening policy and add the optional narrowing phase in Section 7.4 after the
checked baseline and useful guard refinements work.

Fuel makes the Gallina solver total without a convergence proof for the chosen
schedule. Fuel exhaustion returns `Unknown FuelExhausted`; an intermediate
invariant is not silently accepted. This does not promise completion within
physical memory or wall-clock limits.

### 7.2 Independent invariant validation

After candidate generation, run a Gallina checker which verifies:

- Program, configuration, and representation well-formedness.
- The initial memory is included at entry.
- For every program point and every abstract successor contribution, that
  contribution is included in the candidate state at the destination.

The checker constructs successors itself from the validated program and the
candidate state. It must not trust a solver-supplied edge list, processed-node
list, or claim that an empty worklist proves closure. Missing invariant entries
have an explicit default, and every legitimate point is enumerated.

Prove acceptance implies inductiveness. Induct on concrete reachability to
obtain coverage of every reachable memory. The existing `invariant_sound` and
`checked_invariant_absence` are models for this argument; their current
specialization to total integer memory prevents direct reuse unchanged. Extract
a generic reachability-invariant lemma or prove its skeleton-model counterpart.
The runtime proof need not construct classical abstractions or infinite joins.

The solver and checker are both extracted. Candidate generation does not need
its own convergence theorem for accepted-result soundness. Widening and join
laws are still proved to support meaningful solver behavior, representation
invariants, and precision reasoning.

### 7.3 Result interface

Use a result type that preserves the distinction between a checked result and
failure. A proposed shape is:

```text
AnalysisResult :=
  InvalidProgram(reason)
| Unknown(reason)
| Checked(invariant, candidates, statistics)

Candidate := P1Candidate(point, variable)
           | P2Candidate(point, variable, distinct_variable)
```

Only checked invariants feed candidate enumeration. `Checked` with no candidates
means verified absence of both properties. A nonempty candidate list means the
analysis cannot exclude a watermark; it is not a concrete witness or an ownership
proof. Results can additionally report P1 and P2 exclusions separately.

Do not implement failure as an empty map or empty candidate list. The skeleton's
current `analysis |> watermarks` interface needs adjustment so `Unknown` cannot
be printed as a successful empty result. Preserve the existing CLI options while
documenting explicit status output and the representation of P2 pairs. Check TA
format requirements before freezing output syntax.

Candidate ordering and pair normalization should be deterministic. Conversion
back to source names and labels must be total for checked programs.

### 7.4 Optional narrowing after filter refinement

Narrowing is a precision phase, not a requirement for accepted-result soundness.
The initial targets are interval bounds lost through widening. The residue and
points-to components already use finite joins.

First compute and validate a widened invariant. Optionally run a small,
configurable number of descending refinement rounds in Gallina, recomputing
contributions with the refined filters. Validate the refined invariant before
using it for watermark classification. If validation fails, retain the already
validated widened invariant. Exhausting the optional refinement budget need
not discard that valid baseline result.

Keep this budget separate from candidate-generation fuel. A bounded optional
phase avoids needing a narrowing-convergence proof before integration. State
and prove the intended representation and refinement properties of the narrowing
implementation; final invariant validation establishes coverage for the result
actually accepted.

Implement F1-F3 before judging narrowing's benefit: a guard such as `x < 100`
must contribute useful bounds for descending iteration to recover them. Measure
precision gains, extra transfers, runtime, and memory with narrowing enabled
and disabled. More narrowing rounds do not guarantee a conclusive result.

## 8. Proof contracts

The following are target theorem shapes, not declarations already present in
the repository. All runtime configuration and well-formedness assumptions must
be explicit or discharged by validation.

```text
transfer_sound:
  represents(a, m) and concrete_step(P, l, m, l', m')
  implies some abstract contribution (l', a') covers m'

check_invariant_sound:
  validate_program(cfg, P) = true and check_invariant(cfg, P, I) = true
  implies forall l m,
    reachable_from_empty(cfg, P, l, m) -> represents(I[l], m)

analyze_checked_sound:
  analyze(cfg, fuel, P) = Checked(I, candidates, stats)
  implies forall l m,
    reachable_from_empty(cfg, P, l, m) -> represents(I[l], m)

analyze_absence_sound:
  analyze(cfg, fuel, P) = Checked(I, [], stats)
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
build. Target names below are proposed and must be implemented before use:

```text
make watercheck-extract   # build required .vo files, then generate .ml/.mli
make watercheck          # extraction, then build with watercheck's local switch
make watercheck-check    # proof audit, regeneration, and integration checks
```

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
classification. Exceptions and resource exhaustion produce failure or `Unknown`,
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
| Existing examples | Examples 1/2 exclude both watermarks; example 3 allows a watermark through input; example 4 allows P1 for `xp = 260524`. These are target outcomes after implementation, not current analysis results. |
| Initialization and tags | Empty entry state, read-before-write, mixed initialized/undefined paths, mixed integer/location paths, missing pointer target. |
| Pointer behavior | Singleton alias, several possible aliases, self-aliasing, pointer overwrite, wrong-tag fault. |
| Expressions | Primitive comparisons with independent reads; `x-x`, `x+x`, repeated `readInt`, and nonlinear expressions. |
| Refined filters | Both branches of all six comparisons, integer extrema, endpoint/interior disequalities, nonzero guards beyond 1, relational orientation/self-comparisons, interval/congruence alignment, mixed-tag templates, and multi-alias dereferences. Retain 260524 under `x <> 123`. |
| Overflow | Source integer extrema, wrapping addition/multiplication/negation, comparison boundaries, and template updates that would be wrong under unbounded source arithmetic. |
| P1 | Exact 123, 260524, negative congruent values, exclusions by either residue component, and joins containing different residues. |
| P2 | Distinct-variable requirement, constants summing to 123, copied integers whose mathematical sum is even, and conditional/mixed-tag templates. |
| Control flow | Both branch outcomes, unreachable branches, nested repeat, first-iteration body entry, ghost-label goto, computed targets, invalid and negative targets, and nonterminating cycles. |
| Certification | Reject known invalid candidates: missing required entry coverage, an unreachable marker at a concretely reachable point, or a successor narrowed to exclude a known execution. Omitted solver edges must not bypass the checker's own closure checks. |
| Result handling | Fuel exhaustion and failed validation stay distinct from a checked empty candidate list. |
| Optional narrowing | Compare widened and refined bounds, revalidate every accepted result, retain the checked baseline when refinement is rejected, and stop cleanly at the optional budget. |

Use a small executable concrete semantics in Rocq, parameterized by a finite
input stream and execution fuel, as a differential-testing oracle, and connect
its steps to the formal step relation. Compare final memories and faults with
the unchanged skeleton interpreter on corresponding terminating inputs. Use a
test-only tracing adapter if step-by-step comparison with OCaml is needed, and
check that the Rocq oracle's trace states are included in accepted abstract
invariants. A test trace cannot establish coverage of all inputs; the soundness
proof supplies that guarantee.

Mutation tests of the invariant checker are particularly valuable because they
exercise the acceptance boundary independently of the solver's usual outputs.

### 10.3 Performance

Benchmark native compiled code with parsing, solver work, and final checking
measured separately. Record:

- Elapsed time, allocation/GC statistics, and peak resident memory.
- Program points, variables, template count, and reachable-point count.
- Worklist pops, updates, queue size, widening applications, filter reductions,
  and optional narrowing rounds.
- Residue cardinalities, descriptor sizes, and candidate count.
- Tool versions, machine configuration, integer profile, fuel, filter budgets,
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
coarse alias joins, overflow fallback, widening, independent residue components,
or exhausted analysis fuel. An actual possible watermark should not be described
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
| M0: setup | Existing local OCaml build environment and this plan. | Skeleton builds and four concrete examples match expected output. Setup is complete; this document records the proposed next stages. |
| M1: semantic alignment | Skeleton-shaped Rocq language, word arithmetic, partial tagged memory, CFG, and validation. | Boundary tests and differential runs cover the semantic differences; word width and P2 interpretation are explicit. |
| M2: executable domains | Pure scalar/residue modules, finite abstract memory, representation invariants, join/order operations. | Laws are proved; scalar and domain code extracts without unresolved informative axioms and runs under OCaml 5.3.0. |
| M3: local analysis | Expression/statement transfers, filters, and local simulation. | Pointer, initialization, comparison, and overflow cases pass; every source step has a proved abstract cover. Integrate F1-F3 in stages before optional narrowing; F4 follows the checked baseline if needed. |
| M4: checked analyzer | Fuel-bounded solver, invariant checker, watermark enumeration, and public result theorem. | Corrupted invariants are rejected; accepted invariants cover reachability; a checked empty candidate list implies absence. |
| M5: integrated executable | Generated core library, thin bridge, explicit statuses, and reproducible build targets. | Clean regeneration/build works; examples run through `-analyze`; failures cannot appear as absence. |
| M6: evaluation | TA suite results, benchmark data, precision explanations, assumptions/provenance report. | Required report and presentation evidence are complete; no unsupported verification or performance claim remains. |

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
| Fuel or widening makes many cases inconclusive. | Report explicit reasons; tune after the certified baseline, without accepting partial invariants. |
| Word wrapping destroys useful numeric relationships. | Prove no-overflow fast paths and retain unaffected constraints; add precise wrap handling only as a proved improvement. |
| An optimization introduces trusted handwritten semantic code. | Keep it in Gallina or explicitly account for and justify the added trust boundary. |
| Generated code is stale or submission dependencies are unavailable. | Regenerate during checks and packaging; record provenance and test the submission build path. |

The immediate next implementation task is M1: define the skeleton-matching
semantic contract in Rocq and its executable CFG, then establish the small
semantic regression suite before changing the analyzer's behavior.

## References

- [Project 3 assignment](project3.pdf).
- [Overall project and language description](../project.pdf).
- [Project 2 design and precision discussion](../project2/project2_solution.tex).
- [Existing invariant soundness proof](../../src/Abstract/TransitionSound.v).
- [Existing watermark absence proof](../../src/Watermark/Domain.v).
- [Skeleton syntax](../../watercheck/lib/syntax.ml) and
  [concrete interpreter](../../watercheck/lib/analyzer.ml).
- [Rocq 9.0 extraction manual](https://rocq-prover.org/doc/V9.0.0/refman/addendum/extraction.html),
  including representation mappings and the treatment of informative axioms.
- [Forward-backward interval filtering lecture notes](https://davidpichardie.github.io/teaching/M2/SOS/SOS-lecture-05-intervals-galois.pdf).
- [Cousot and Cousot on widening and narrowing](https://www.di.ens.fr/~cousot/COUSOTpapers/PLILP92.shtml).
