# Project 3 benchmark results

Retested on 2026-12-05 on an Intel Core i9-12900KF using revision `fbd793f`
with the widening delay set to 10 in the working tree.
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

**22 of 24** cases matched the expected result. The only false positive was
`no-watermark/11.d`. The run of `watermark/12.d` hit the 30-second cutoff.

| Case | Result | Expected result | Time (s) | Lines of code | Distinct variables |
| --- | --- | --- | ---: | ---: | ---: |
| [no-watermark/01.d](../../watercheck/examples/no-watermark/01.d) | None | No watermark | 0.002 | 1 | 1 |
| [no-watermark/02.d](../../watercheck/examples/no-watermark/02.d) | None | No watermark | 0.002 | 5 | 4 |
| [no-watermark/03.d](../../watercheck/examples/no-watermark/03.d) | None | No watermark | 0.002 | 4 | 1 |
| [no-watermark/04.d](../../watercheck/examples/no-watermark/04.d) | None | No watermark | 0.002 | 2 | 2 |
| [no-watermark/05.d](../../watercheck/examples/no-watermark/05.d) | None | No watermark | 0.005 | 12 | 4 |
| [no-watermark/06.d](../../watercheck/examples/no-watermark/06.d) | None | No watermark | 0.002 | 5 | 4 |
| [no-watermark/07.d](../../watercheck/examples/no-watermark/07.d) | None | No watermark | 0.009 | 6 | 2 |
| [no-watermark/08.d](../../watercheck/examples/no-watermark/08.d) | None | No watermark | 0.003 | 6 | 3 |
| [no-watermark/09.d](../../watercheck/examples/no-watermark/09.d) | None | No watermark | 0.566 | 26 | 20 |
| [no-watermark/10.d](../../watercheck/examples/no-watermark/10.d) | None | No watermark | 2.829 | 53 | 22 |
| [no-watermark/11.d](../../watercheck/examples/no-watermark/11.d) | Candidates | No watermark | 0.031 | 8 | 2 |
| [no-watermark/12.d](../../watercheck/examples/no-watermark/12.d) | None | No watermark | 8.336 | 50 | 27 |
| [watermark/01.d](../../watercheck/examples/watermark/01.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/02.d](../../watercheck/examples/watermark/02.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/03.d](../../watercheck/examples/watermark/03.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/04.d](../../watercheck/examples/watermark/04.d) | Candidates | Watermark | 0.002 | 2 | 2 |
| [watermark/05.d](../../watercheck/examples/watermark/05.d) | Candidates | Watermark | 0.003 | 5 | 3 |
| [watermark/06.d](../../watercheck/examples/watermark/06.d) | Candidates | Watermark | 0.003 | 8 | 4 |
| [watermark/07.d](../../watercheck/examples/watermark/07.d) | Candidates | Watermark | 0.002 | 4 | 3 |
| [watermark/08.d](../../watercheck/examples/watermark/08.d) | Candidates | Watermark | 0.004 | 6 | 2 |
| [watermark/09.d](../../watercheck/examples/watermark/09.d) | Candidates | Watermark | 0.009 | 6 | 2 |
| [watermark/10.d](../../watercheck/examples/watermark/10.d) | Candidates | Watermark | 0.514 | 27 | 20 |
| [watermark/11.d](../../watercheck/examples/watermark/11.d) | Candidates | Watermark | 0.032 | 6 | 2 |
| [watermark/12.d](../../watercheck/examples/watermark/12.d) | Timeout | Watermark | ≥30.000 | 12000 | 21 |

In `no-watermark/09.d`, the first call to the multiplication block contributes
bottom for `p1 + p3` because neither variable has been assigned. The later
calls where both have integer values establish a stored sum of `[2000, 2018]`
at `L4`. The analyzer reports zero candidates. [Initial pair descriptors](../../src/Project3/Executable/Memory.v#L73)

## Remaining false alarm

`no-watermark/11.d` reports seven P1 candidates for `j` and seven P2
candidates for `i + j`. P1 checks for residue 123 modulo 260401. P2 checks
for an exact sum of 123 across two distinct variables.

The loop runs 80 times. After incrementing `i`, the concrete sum `i + j` is
101. After decrementing `j`, the sum is 100. The assignment transfer
recomputes the sum from the separate operand bounds, so the `i < 80` guard
cannot use that relation to keep `j` within its concrete range `[20, 100]`.
The abstract lower bound for `j` falls far enough that `j - 1` can underflow
in the analysis. After wrapping, `j` spans the full signed word range with
unrestricted residues. At the loop exit, the analyzer knows `i = 80` and
still admits both a P1 value for `j` and a P2 value for `i + j`. [Case 11](../../watercheck/examples/no-watermark/11.d) ·
[Assignment transfer](../../src/Project3/Executable/Transfer.v) ·
[Wrapping arithmetic](../../src/Project3/Executable/Scalar.v)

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
