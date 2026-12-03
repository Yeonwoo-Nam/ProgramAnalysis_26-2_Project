#!/usr/bin/env python3
"""Native CLI regressions and differential tests against the Rocq test oracle."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SWITCH = ROOT / "watercheck"
BIN = SWITCH / "_build/default/bin/main.exe"
ORACLE = SWITCH / "_build/default/tests/checks.exe"
COUNT = 0


def run(args, data="", timeout=15):
    return subprocess.run([str(a) for a in args], input=data, text=True,
                          capture_output=True, timeout=timeout, cwd=ROOT)


def require(ok, message):
    global COUNT
    if not ok:
        raise AssertionError(message)
    COUNT += 1


def main():
    subprocess.run(["opam", "exec", f"--switch={SWITCH}", "--", "dune", "runtest",
                    "--root", str(SWITCH)], check=True, cwd=ROOT)
    with tempfile.TemporaryDirectory(prefix="watercheck-tests-") as tmp:
        source = Path(tmp) / "case.d"

        def analyze(text, *options):
            source.write_text(text + "\n")
            return run([BIN, "-analyze", *options, source])

        cases = [
            ("x:=0", "ABSENT"),
            ("x:=123", "MAYBE"),
            ("x:=260524", "MAYBE"),
            ("x:=-260278", "MAYBE"),
            ("x:=60; y:=63", "MAYBE"),
            ("x:=122", "ABSENT"),
            ("x:=124", "ABSENT"),
            ("x:=readInt; y:=x", "ABSENT"),
            ("x:=readInt; y:=readInt", "ABSENT"),
            ("x:=readInt; if x then y:=0 else y:=123", "ABSENT"),
            ("x:=0; repeat x:=x+1 while x<100", "ABSENT"),
            ("p:=&x; *p:=123", "MAYBE"),
            ("x:=y", "ABSENT"),
            ("x:=&y; z:=+x", "ABSENT"),
            ("x:=0; repeat x:=x while 1", "ABSENT"),
        ]
        for text, expected in cases:
            p = analyze(text)
            require(p.returncode == 0 and p.stdout.startswith(expected), (text, p))
        p = analyze("x:=readInt-124; y:=x")
        require(p.returncode == 0 and p.stdout.startswith("MAYBE") and
                "P2 (" not in p.stdout, "copied sum must be even")
        p = analyze("x:=readInt-124; y:=readInt-124")
        require(p.returncode == 0 and "P2 (END, x, y)" in p.stdout,
                "independent shifted reads may sum to 123")
        p = analyze("r:=readInt-readInt")
        require(p.returncode == 0 and "P1 (END, r)" in p.stdout,
                "independent reads may differ by 123")
        p = analyze("x:=0; repeat x:=x+1 while x<100", "-narrow")
        require(p.stdout.startswith("ABSENT"), p)
        for options in [("-residue-limit", "1", "-residue-delay", "0"),
                        ("-residue-limit", "1000000", "-residue-delay", "1000")]:
            p = analyze("x:=0; repeat x:=x+1 while x<100", *options)
            require(p.returncode == 0 and p.stdout.startswith("ABSENT"), p)
        for text, options in [("x:=", []), ("x:=123", ["-widen-delay", "-1"]),
                              ("x:=123", ["-residue-limit", "-1"]),
                              ("x:=123", ["-residue-delay", "-1"]),
                              ("x:=123", ["-narrow-rounds", "1001"]),
                              ("x:=123", ["-fuel", "0"])]:
            p = analyze(text, *options)
            require(p.returncode != 0 and "ABSENT" not in p.stdout, p)
        for n, expected in [(1, "ABSENT"), (2, "ABSENT"), (3, "MAYBE"), (4, "MAYBE")]:
            p = run([BIN, "-analyze", SWITCH / f"examples/{n}.d"])
            require(p.returncode == 0 and p.stdout.startswith(expected), (n, p))

        def differential(text, inputs=(), expected=None):
            source.write_text(text + "\n")
            concrete = run([BIN, "-tintp", source], "".join(f"{v}\n" for v in inputs))
            oracle = run([ORACLE, "--oracle", source, *map(str, inputs)])
            actual = concrete.stdout.strip() if concrete.returncode == 0 else "FAULT"
            require(oracle.returncode == 0 and oracle.stdout.strip() == actual,
                    (text, inputs, concrete, oracle))
            if expected is not None:
                require(actual == expected, (inputs, actual, expected))

        for n in [124, 260523]:
            differential("x:=readInt", [n], expected=f"[x ↦ {n}]")
        for n in [123, 260524]:
            differential("x:=readInt", [n], expected="FAULT")
        values = [124, 125, 126, 2389, 260400, 260522, 260523]
        for op in ["+", "-", "*", "=", "<>", "<", ">", "<=", ">="]:
            for x in values:
                for y in values:
                    differential(f"x:=readInt; y:=readInt; r:=x {op} y", [x, y])
        for x in values:
            differential("x:=readInt; r:=-x", [x])
            differential("x:=readInt; r:=+x", [x])
        # OCaml's signed integer payload has 63 bits on this required platform.
        differential(f"x:={2**62-1}; r:=x+1")
        differential(f"x:=-{2**62-1}-1; r:=-x; s:=x*(-1)")
        # Targets 3 and 4 re-enter this goto forever without another read.
        for n in [1, 2, 5, 6, 7, 8, 9, 10, 11]:
            differential("x:=readInt; goto x-124; y:=7; repeat z:=1 while 0", [124+n])
        for text, inputs in [
            ("r:=(readInt<>readInt)+(readInt<=readInt)",[124,125,128,127]),
            ("r:=readInt-readInt",[247,124]),
            ("x:=0; repeat x:=x+1 while x<8",[]),
            ("repeat (repeat x:=1 while 0) while 0",[]),
            ("x:=readInt; if x then y:=1 else y:=2",[124]),
            ("p:=&p; *p:=&x; *p:=123",[]),
            ("x:=readInt; if x>124 then p:=&a else p:=&b; *p:=123",[125]),
            ("x:=readInt; if x>124 then p:=&a else p:=&b; *p:=123",[124]),
            ("x:=readInt; goto x-125",[124]),
            ("x:=readInt; goto x",[999]),
            ("x:=y",[]), ("p:=1; *p:=123",[]),
            ("p:=&x; y:=*p",[]), ("x:=&y; z:=+x",[]),
            ("x:=&y; z:=x+1",[]),
        ]:
            differential(text, inputs)
    print(f"Watercheck integration/differential checks passed: {COUNT}")


if __name__ == "__main__":
    main()
