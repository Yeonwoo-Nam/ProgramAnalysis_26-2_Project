# Project 3 benchmark results

Retested on 2026-12-05 on an Intel Core i9-12900KF using revision `179d8fc`
with direct literal jumps and early bottom rejection in the working tree.
The release build used OCaml 5.3.0, Dune 3.24.1, Menhir 20260209, and the
four grader files from starter commit `cd2bf60`. Each case ran with
`_build/default/bin/main.exe -analyze` with narrowing enabled, a widening
delay of 10, a cyclic residue growth delay of 2, and a residue ceiling of 32.

Expected results come from the example directories. **Candidates** means the
analyzer reported at least one candidate. **None** means it printed an empty result line.
Times are wall-clock seconds from one run per case, including startup and
parsing, with a 30-second local cutoff. Lines of code count nonblank,
non-comment source lines.
The variable count includes each distinct identifier in the parsed program,
including assignment targets, address operands, and dereferences.

**23 of 24** cases matched the expected result, with zero false positives.
`watermark/12.d` hit the 30-second cutoff.

The same 23 cases completed before and after the jump changes. Their total
wall-clock time went from 12.200 s to 11.818 s.

| Case | Result | Expected result | Time (s) | Lines of code | Distinct variables |
| --- | --- | --- | ---: | ---: | ---: |
| [no-watermark/01.d](../../watercheck/examples/no-watermark/01.d) | None | No watermark | 0.002 | 1 | 1 |
| [no-watermark/02.d](../../watercheck/examples/no-watermark/02.d) | None | No watermark | 0.002 | 5 | 4 |
| [no-watermark/03.d](../../watercheck/examples/no-watermark/03.d) | None | No watermark | 0.002 | 4 | 1 |
| [no-watermark/04.d](../../watercheck/examples/no-watermark/04.d) | None | No watermark | 0.002 | 2 | 2 |
| [no-watermark/05.d](../../watercheck/examples/no-watermark/05.d) | None | No watermark | 0.005 | 12 | 4 |
| [no-watermark/06.d](../../watercheck/examples/no-watermark/06.d) | None | No watermark | 0.002 | 5 | 4 |
| [no-watermark/07.d](../../watercheck/examples/no-watermark/07.d) | None | No watermark | 0.013 | 6 | 2 |
| [no-watermark/08.d](../../watercheck/examples/no-watermark/08.d) | None | No watermark | 0.004 | 6 | 3 |
| [no-watermark/09.d](../../watercheck/examples/no-watermark/09.d) | None | No watermark | 0.530 | 26 | 20 |
| [no-watermark/10.d](../../watercheck/examples/no-watermark/10.d) | None | No watermark | 2.956 | 53 | 22 |
| [no-watermark/11.d](../../watercheck/examples/no-watermark/11.d) | None | No watermark | 0.022 | 8 | 2 |
| [no-watermark/12.d](../../watercheck/examples/no-watermark/12.d) | None | No watermark | 7.735 | 50 | 27 |
| [watermark/01.d](../../watercheck/examples/watermark/01.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/02.d](../../watercheck/examples/watermark/02.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/03.d](../../watercheck/examples/watermark/03.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/04.d](../../watercheck/examples/watermark/04.d) | Candidates | Watermark | 0.002 | 2 | 2 |
| [watermark/05.d](../../watercheck/examples/watermark/05.d) | Candidates | Watermark | 0.003 | 5 | 3 |
| [watermark/06.d](../../watercheck/examples/watermark/06.d) | Candidates | Watermark | 0.004 | 8 | 4 |
| [watermark/07.d](../../watercheck/examples/watermark/07.d) | Candidates | Watermark | 0.002 | 4 | 3 |
| [watermark/08.d](../../watercheck/examples/watermark/08.d) | Candidates | Watermark | 0.005 | 6 | 2 |
| [watermark/09.d](../../watercheck/examples/watermark/09.d) | Candidates | Watermark | 0.009 | 6 | 2 |
| [watermark/10.d](../../watercheck/examples/watermark/10.d) | Candidates | Watermark | 0.487 | 27 | 20 |
| [watermark/11.d](../../watercheck/examples/watermark/11.d) | Candidates | Watermark | 0.025 | 6 | 2 |
| [watermark/12.d](../../watercheck/examples/watermark/12.d) | Timeout | Watermark | ≥30.000 | 12000 | 21 |

In `no-watermark/09.d`, the first call to the multiplication block contributes
bottom for `p1 + p3` because neither variable has been assigned. The later
calls where both have integer values establish a stored sum of `[2000, 2018]`
at `L4`. The analyzer reports zero candidates. [Initial pair descriptors](../../src/Project3/Executable/Memory.v#L73)

## Effect of preserving pair relations

For `x := x + k`, `x := k + x`, and `x := x - k` with a literal `k`, the
assignment transfer translates the stored pair sum and difference when the
operand interval rules out machine wraparound. It intersects the translated
intervals with the intervals computed from the updated cells. The existing
transfer is used when wraparound is possible. [Assignment transfer](../../src/Project3/Executable/Transfer.v)

In `no-watermark/11.d`, the stored sum is 101 after `i := i + 1` and 100
after `j := j - 1`. The loop exit guard fixes `i = 80`, so the filter
recovers `j = 20`. The previous delay-10 run reported seven residue
candidates for `j` and seven exact-sum candidates for `i + j`. The new run
reports zero. [Case 11](../../watercheck/examples/no-watermark/11.d) ·
[Relation filtering](../../src/Project3/Executable/Filter.v)

In the separate `examples/3.d` regression, the five P1 candidates for `y`
remain, and all five P2 false candidates for `x + y` are gone. [Example 3](../../watercheck/examples/3.d)

## Effect of direct jump handling

Literal jumps now dispatch directly to the normal or ghost label, or to
`END` when the label is absent. Narrowing uses the same destination. The
worklist skips bottom contributions before checking point membership,
including contributions from computed jumps.
[Jump transfer](../../src/Project3/Executable/Transfer.v) ·
[Narrowing dependencies](../../src/Project3/Executable/NarrowingWorklist.v) ·
[Worklist updates](../../src/Project3/Executable/Solver.v)

`watermark/12.d` contains 485 literal jumps and 36,080 control-flow points,
including `END`. In the earlier profile, each visit to the first jump
generated 36,080 contributions and spent about 1.9 s scanning the worklist's
point list. With both changes, that jump contributes one state. In an
instrumented run, validation and solver setup still took about 8.7 s. By
10,000 worklist dequeues, successor processing had taken 6.3 s and dependency
history updates had taken 3.8 s. The 30-second cutoff was still reached
during the solver. [Watermark case 12](../../watercheck/examples/watermark/12.d)

## Indexed analysis with narrowing disabled

The diagnostic run used revision `8b721b5` with working-tree changes for indexed
instruction lookup, indexed label validation and solver-point membership, and
scalar-only arithmetic for pair descriptors. The release executable ran
`watermark/12.d` with `-analyze -no-narrow` and hit the 600-second timeout
(exit status 124). It produced no candidate output. The run took 600.57 s of
wall time and 600.50 s of CPU time, with a peak RSS of 17.39 GiB.

A separate measurement of label validation, CFG compilation, and solver-point
setup brought the combined time for those phases from 8.54 s to 1.75 s.
[Indexed CFG and validation](../../src/Project3/Skeleton/ControlFlow.v) ·
[Solver point index](../../src/Project3/Executable/Solver.v) ·
[Pair arithmetic](../../src/Project3/Executable/Transfer.v)

## Conditional narrowing

Compared `-narrow` with `-narrow-if-maybe` on all 24 cases using the same
OCaml 5.3.0 release executable at `373fc18` plus the conditional narrowing
change. Both modes used widening delay 10, residue growth delay 2, and residue
ceiling 32. The wall times include process startup and parsing. Runs were
sequential and alternated mode order. The completed cases show the median of
three runs per mode. The timeout case ran once per mode with a 30-second
cutoff.

| Case | Always narrow (s) | Narrow if maybe (s) |
| --- | ---: | ---: |
| no-watermark/01.d | 0.0017 | 0.0015 |
| no-watermark/02.d | 0.0022 | 0.0020 |
| no-watermark/03.d | 0.0018 | 0.0018 |
| no-watermark/04.d | 0.0017 | 0.0017 |
| no-watermark/05.d | 0.0049 | 0.0039 |
| no-watermark/06.d | 0.0020 | 0.0019 |
| no-watermark/07.d | 0.0092 | 0.0098 |
| no-watermark/08.d | 0.0038 | 0.0036 |
| no-watermark/09.d | 0.5122 | 0.4311 |
| no-watermark/10.d | 2.5377 | 1.9518 |
| no-watermark/11.d | 0.0204 | 0.0167 |
| no-watermark/12.d | 4.7099 | 4.1362 |
| watermark/01.d | 0.0023 | 0.0022 |
| watermark/02.d | 0.0018 | 0.0018 |
| watermark/03.d | 0.0019 | 0.0019 |
| watermark/04.d | 0.0020 | 0.0022 |
| watermark/05.d | 0.0032 | 0.0034 |
| watermark/06.d | 0.0032 | 0.0030 |
| watermark/07.d | 0.0017 | 0.0018 |
| watermark/08.d | 0.0056 | 0.0055 |
| watermark/09.d | 0.0091 | 0.0090 |
| watermark/10.d | 0.4551 | 0.4614 |
| watermark/11.d | 0.0292 | 0.0238 |
| watermark/12.d | 30.0750 (timeout) | 30.0761 (timeout) |
| **Sum of 23 completed medians** | **8.3226** | **7.0779** |
| **Sum including the timeout run** | **38.3976** | **37.1540** |

The completed cases took **15.0% less time** in total and printed identical
output. The total including the timeout was **3.2% lower**. Widening alone
ruled out all candidates on the 12 `no-watermark` cases, so those skipped
narrowing. The 11 completed `watermark` cases still ran narrowing. The CLI and
the grader's `Analyzer.analysis` entry point now default to conditional narrowing.

## Where the gotos land

The parser numbers command nodes in the AST, including sequences. `goto 4`
jumps to the command node numbered 4, written `L4` in this report. A sequence
label appears on its own in the `-pp` output and leads into the first command
of that sequence. The table gives the original source line where each target
starts. [Label numbering](../../watercheck/lib/syntax.ml#L97) ·
[Jump dispatch](../../src/Project3/Skeleton/ControlFlow.v#L16)

| Case | Jump | Destination in the source |
| --- | --- | --- |
| [10.d](../../watercheck/examples/no-watermark/10.d) | `goto 62` | `L62` at line 21, `d0 := readInt`. |
| 10.d | `goto 4` | `L4` at line 3, `res := 1000 + x + x`. |
| 10.d | `goto ret` | `L103`, `L112`, and `L129` lead to the result assignments to `p0`, `p2`, and `p4` on lines 29, 31, and 36, respectively. |
| 10.d | `goto 12` | `L12` at line 7, the first reduction test `if r >= 533301248`. |
| 10.d | `goto mret` | `L165` at line 58, the sequence that starts with `tag := r`. |
| [12.d](../../watercheck/examples/no-watermark/12.d) | `goto 8` | `L8` at line 6, `n := readInt`. |
| 12.d | `goto 4` | `L4` at line 3, `res := 1000 + x * y`. |
| 12.d | `goto ret` | `L93`, `L104`, `L116`, and `L125` lead to `r0 := res` through `r3 := res` on lines 22, 24, 27, and 29, respectively. |

From the repository root, the benchmark build can print the labeled AST for
comparison with the numbered source.

```sh
watercheck/_build/default/bin/main.exe -pp watercheck/examples/no-watermark/12.d
nl -ba watercheck/examples/no-watermark/12.d
```
