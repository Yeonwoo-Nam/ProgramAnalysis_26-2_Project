#!/usr/bin/env python3
"""Reproducible native measurements; run after make watercheck-check."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SWITCH = ROOT / "watercheck"
BENCH = SWITCH / "_build/default/tests/checks.exe"


def output(command):
    return subprocess.check_output(command, text=True, cwd=ROOT).strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repetitions", type=int, default=5)
    parser.add_argument("--output", type=Path, default=ROOT / "doc/project3/benchmark_results.json")
    parser.add_argument("--widen-delay", type=int, help="updates before widening (uses the analyzer default if omitted)")
    parser.add_argument("--residue-limit", type=int, default=32)
    parser.add_argument("--residue-delay", type=int, default=2)
    args = parser.parse_args()
    if args.repetitions < 1:
        parser.error("repetitions must be positive")
    if args.widen_delay is None:
        args.widen_delay = int(output([str(BENCH), "--benchmark-default-widen-delay"]))
    if min(args.widen_delay, args.residue_limit, args.residue_delay) < 0:
        parser.error("widening controls must be nonnegative")
    cases = {f"example{i}": (SWITCH / f"examples/{i}.d").read_text() for i in range(1, 5)}
    cases.update({
        "straight200": "x:=0;" + ";".join("x:=x+2" for _ in range(200)),
        "variables20": ";".join(f"x{i}:={i}" for i in range(20)),
        "branch10": "r:=readInt;" + ";".join(
            f"(if r>124 then x{i}:={i} else x{i}:={i+2})" for i in range(10)),
        "pointer_join": "r:=readInt; (if r>124 then p:=&a else p:=&b); *p:=7; y:=*p",
        "bounded_loop100": "x:=0; repeat x:=x+1 while x<100",
        "computed_goto": "target:=readInt-124; goto target; x:=1; y:=2; z:=3; goto 999",
    })
    def choices(values):
        result = f"x:={values[-1]}"
        for value in reversed(values[:-1]):
            result = f"(if readInt>124 then x:={value} else {result})"
        return result
    cases["acyclic_join40"] = f"if readInt>124 then {choices(list(range(20)))} else {choices(list(range(20,40)))}"
    measurements = []
    with tempfile.TemporaryDirectory(prefix="watercheck-benchmark-") as temp:
        temp = Path(temp)
        for name, text in cases.items():
            source = temp / f"{name}.d"
            source.write_text(text + "\n")
            for narrow in [False, True]:
                runs = []
                for _ in range(args.repetitions):
                    rss_file = temp / "rss"
                    p = subprocess.run(["/usr/bin/time", "-f", "%M", "-o", str(rss_file),
                                        str(BENCH), "--benchmark", str(source), str(narrow).lower(),
                                        str(args.widen_delay), str(args.residue_limit), str(args.residue_delay)],
                                       check=True, capture_output=True, text=True, timeout=30)
                    row = json.loads(p.stdout)
                    row["peak_rss_kib"] = int(rss_file.read_text())
                    runs.append(row)
                median = {k: statistics.median(r[k] for r in runs)
                          for k in runs[0] if k != "status"}
                measurements.append({"case": name, "narrow": narrow,
                                     "status": runs[0]["status"], "median": median, "runs": runs})
                print(f"{name} narrow={narrow}: {runs[0]['status']} "
                      f"solve={median['solve_ms']:.3f}ms rss={median['peak_rss_kib']}KiB", flush=True)
    cpu = next((line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name")), platform.machine())
    report = {
        "measured_utc": datetime.now(timezone.utc).isoformat(),
        "machine": {"platform": platform.platform(), "cpu": cpu,
                    "memory": Path("/proc/meminfo").read_text().splitlines()[0]},
        "ocaml": output(["opam", "exec", f"--switch={SWITCH}", "--", "ocamlc", "-version"]),
        "dune": output(["opam", "exec", f"--switch={SWITCH}", "--", "dune", "--version"]),
        "settings": {"source_word_bits": 63, "source_input_range": [124, 260523],
                     "termination": "direct widening rank; narrowing potential and queue length", "widen_delay": args.widen_delay,
                     "residue_widen_limit": args.residue_limit, "residue_growth_delay": args.residue_delay,
                     "residue_widening": "dependency cycles; growing components only",
                     "narrowing": "worklist; interval endpoints and residue intersections",
                     "residue_product_cap": 4096, "finite_reduction_width": 256,
                     "repetitions": args.repetitions, "timing": "native OCaml; milliseconds; medians",
                     "rss": "KiB; GNU time per process; includes runtime and parser",
                     "allocation": "OCaml words (8 bytes here); whole measured pipeline"},
        "measurements": measurements,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
