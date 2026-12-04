# Project 3 benchmark results

Retested on 2026-12-05 on an Intel Core i9-12900KF using revision `3299563`
with the working-tree change that initializes pairwise descriptors to bottom.
The release build used OCaml 5.3.0, Dune 3.24.1, Menhir 20260209, and the
four grader files from starter commit `cd2bf60`. Each case ran with
`_build/default/bin/main.exe -analyze` and the library defaults.

Expected results come from the example directories. **Candidates** means the
analyzer reported at least one candidate. **None** means it printed an empty result line.
Times are wall-clock seconds from one run per case, including startup and
parsing, with a 30-second local cutoff. Lines of code count nonblank,
non-comment source lines.
The variable count includes each distinct identifier in the parsed program,
including assignment targets, address operands, and dereferences.

**20 of 24** cases matched the expected result.
The run produced 3 false positives and 1 timeout.

| Case | Result | Expected result | Time (s) | Lines of code | Distinct variables |
| --- | --- | --- | ---: | ---: | ---: |
| [no-watermark/01.d](../../watercheck/examples/no-watermark/01.d) | None | No watermark | 0.002 | 1 | 1 |
| [no-watermark/02.d](../../watercheck/examples/no-watermark/02.d) | None | No watermark | 0.002 | 5 | 4 |
| [no-watermark/03.d](../../watercheck/examples/no-watermark/03.d) | None | No watermark | 0.002 | 4 | 1 |
| [no-watermark/04.d](../../watercheck/examples/no-watermark/04.d) | None | No watermark | 0.002 | 2 | 2 |
| [no-watermark/05.d](../../watercheck/examples/no-watermark/05.d) | None | No watermark | 0.005 | 12 | 4 |
| [no-watermark/06.d](../../watercheck/examples/no-watermark/06.d) | None | No watermark | 0.002 | 5 | 4 |
| [no-watermark/07.d](../../watercheck/examples/no-watermark/07.d) | None | No watermark | 0.010 | 6 | 2 |
| [no-watermark/08.d](../../watercheck/examples/no-watermark/08.d) | None | No watermark | 0.003 | 6 | 3 |
| [no-watermark/09.d](../../watercheck/examples/no-watermark/09.d) | None | No watermark | 1.008 | 26 | 20 |
| [no-watermark/10.d](../../watercheck/examples/no-watermark/10.d) | Candidates | No watermark | 6.103 | 53 | 22 |
| [no-watermark/11.d](../../watercheck/examples/no-watermark/11.d) | Candidates | No watermark | 0.028 | 8 | 2 |
| [no-watermark/12.d](../../watercheck/examples/no-watermark/12.d) | Candidates | No watermark | 8.543 | 50 | 27 |
| [watermark/01.d](../../watercheck/examples/watermark/01.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/02.d](../../watercheck/examples/watermark/02.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/03.d](../../watercheck/examples/watermark/03.d) | Candidates | Watermark | 0.002 | 3 | 3 |
| [watermark/04.d](../../watercheck/examples/watermark/04.d) | Candidates | Watermark | 0.002 | 2 | 2 |
| [watermark/05.d](../../watercheck/examples/watermark/05.d) | Candidates | Watermark | 0.003 | 5 | 3 |
| [watermark/06.d](../../watercheck/examples/watermark/06.d) | Candidates | Watermark | 0.003 | 8 | 4 |
| [watermark/07.d](../../watercheck/examples/watermark/07.d) | Candidates | Watermark | 0.002 | 4 | 3 |
| [watermark/08.d](../../watercheck/examples/watermark/08.d) | Candidates | Watermark | 0.004 | 6 | 2 |
| [watermark/09.d](../../watercheck/examples/watermark/09.d) | Candidates | Watermark | 0.008 | 6 | 2 |
| [watermark/10.d](../../watercheck/examples/watermark/10.d) | Candidates | Watermark | 1.738 | 27 | 20 |
| [watermark/11.d](../../watercheck/examples/watermark/11.d) | Candidates | Watermark | 0.023 | 6 | 2 |
| [watermark/12.d](../../watercheck/examples/watermark/12.d) | Timeout | Watermark | ≥30.000 | 12000 | 21 |

In `no-watermark/09.d`, the first call to the multiplication block contributes
bottom for `p1 + p3` because neither variable has been assigned. The later
calls where both have integer values establish a stored sum of `[2000, 2018]`
at `L4`. The analyzer reports zero candidates. [Initial pair descriptors](../../src/Project3/Executable/Memory.v#L73)

## Remaining false alarms

P1 checks whether an integer variable can have residue 123 modulo 260401.
P2 checks whether two distinct integer variables can sum to exactly 123.
The counts come from the internal candidates before the CLI converts them to
`(label, variable)` tuples. The defaults enable narrowing, with a widening
delay of 3, a cyclic residue growth delay of 2, and a residue ceiling of 32.

| Case | P1 candidates | P2 candidates | P2 candidates whose operand intervals exclude a sum of 123 |
| --- | ---: | ---: | ---: |
| 10.d | 120 | 2315 | 207 |
| 11.d | 7 | 7 | 0 |
| 12.d | 143 | 30 | 0 |

The P2 checker tests the stored pair-sum interval and congruence, then checks
the residues of the sum computed from the two operands. It omits the interval
of that computed sum. A coarse stored pair sum and broad residues can therefore
admit 123 even when adding the individual operand intervals excludes it. The
last column counts such candidates. [P2 check](../../src/Project3/Executable/Watermarks.v)

### Where the gotos land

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
| 12.d | `goto ret` | `L93`, `L104`, `L116`, and `L125` lead to `r0 := res` through `r3 := res` on lines 22, 24, 27, and 29, respectively. The abstract jump also admits `L123` at line 28, the sequence whose first command is the fourth `goto 4`. |

From the repository root, the benchmark build can print the labeled AST for
comparison with the numbered source.

```sh
watercheck/_build/default/bin/main.exe -pp watercheck/examples/no-watermark/12.d
nl -ba watercheck/examples/no-watermark/12.d
```

### 10.d

The loop multiplies `tag` by 2104, reduces `r` by multiples of 260401, and
copies `r` back into `tag`. From `tag = 495`, the reduced values cycle through
`260277, 259906, 124, 495`. Every intermediate `r` has the residue of its
corresponding reduced value and stays at least 124. With the default widening,
the analyzer loses the cycle. At `L12`, the entry to the reduction block, both
`tag` and `r` span the full signed 63-bit range and both residue sets are
unrestricted. Every candidate in this case involves `tag` or `r`.

On the true branch of the first reduction test on line 7, the interval for
`r` starts at 533301248 and `d0` is nonnegative. The operand intervals
therefore exclude a sum of 123, while the stored pair sum and the unrestricted
sum residues still admit it. [Case 10](../../watercheck/examples/no-watermark/10.d)

### 11.d

The loop runs 80 times. Its consecutive updates make `i + j` alternate
between 101 (after incrementing `i`) and 100 (after decrementing `j`).
Throughout the loop `j` lies in `[20, 100]`. The transfer function recomputes
the pair sum from the separate variable bounds after each arithmetic assignment,
losing the relation that would let the `i < 80` guard constrain `j`. The
abstract lower bound for `j` keeps falling. Widening eventually lets `j - 1`
underflow in the abstract state, so the wrapping arithmetic gives `j` the full
signed word range with unrestricted residues. At the loop exit the analyzer
has recovered `i = 80`, while `j` still has that full range. This admits both
P1 on `j` and P2 on `i, j`. [Case 11](../../watercheck/examples/no-watermark/11.d) ·
[Assignment transfer](../../src/Project3/Executable/Transfer.v) ·
[Wrapping arithmetic](../../src/Project3/Executable/Scalar.v)

### 12.d

Four calls share the block at `L4`. The concrete return labels are
`{93, 104, 116, 125}`. The default run merges and widens the call states, and
the resulting abstract `ret` includes 123 in both its interval and its residue
sets at `L4` and at the `goto ret` on line 4. This produces a P1 alarm on
`ret` and lets the analyzer follow a spurious return to `L123`. It also
admits all 30 P2 candidates, each involving `ret` and one of the variables
`w0` through `w3` or `y`. For example, the abstract values `ret = 123`
and `w0 = 0` pass the check at `L4`.

Each concrete product result is in `[1000, 1500]`, so `lo` and `tot` are in
`[1000, 2000]` and `[1000, 3000]` respectively. With default widening the
abstract upper bounds reach 260524 for `lo` and 261524 for `tot`. Both
intervals include 260524, and both variables have unrestricted residues, so
both generate P1 candidates. [Case 12](../../watercheck/examples/no-watermark/12.d) ·
[Computed jump transfer](../../src/Project3/Executable/Transfer.v)
