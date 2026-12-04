#!/usr/bin/env python3
"""Build and exercise the packaged generated sources in an empty directory."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("--rocq", action="store_true", help="also prove and extract without Project12 sources")
    args = parser.parse_args()
    archive = args.archive.resolve()
    with tempfile.TemporaryDirectory(prefix="watercheck-package-") as temp:
        with tarfile.open(archive) as package:
            package.extractall(temp, filter="data")
        unpacked = Path(temp) / "watercheck-source"
        project = unpacked / "watercheck"
        core = project / "verified_core"
        if (unpacked / "src/Project12").exists():
            raise SystemExit("Project 3 package unexpectedly contains Project12 sources")
        manifest = json.loads((core / "provenance.json").read_text())
        files = [(unpacked / name, expected) for name,expected in manifest["source_sha256"].items()]
        files += [(core / name, expected) for name,expected in manifest["generated_sha256"].items()]
        for path, expected in files:
            if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
                raise SystemExit(f"package provenance mismatch: {path}")
        subprocess.run(["opam", "exec", f"--switch={ROOT / 'watercheck'}", "--", "dune", "runtest",
                        "--root", str(project)], check=True, cwd=temp, timeout=60)
        subprocess.run(["opam", "exec", f"--switch={ROOT / 'watercheck'}", "--", "dune", "build",
                        "--profile", "release", "--root", str(project)], check=True, cwd=temp, timeout=60)
        exe = project / "_build/default/bin/main.exe"
        for name, expected in [("1.d", "\n"), ("4.d", "(24, xp); (26, xp); (27, xp); (end, xp)\n")]:
            p = subprocess.run([str(exe), "-analyze", str(project / "examples" / name)],
                               check=True, text=True, capture_output=True, cwd=temp, timeout=15)
            if p.stdout != expected:
                raise SystemExit(f"packaged analyzer regression: {name}: {p.stdout}")
        print("Standalone OCaml package checks passed (no Rocq invocation in this phase).", flush=True)
        if args.rocq:
            subprocess.run(["make", "audit-project3"], check=True, cwd=unpacked, timeout=120)
            subprocess.run(["coqc", "-q", "-R", "src", "DAnalyzer", "extraction/ExtractWatercheck.v"],
                           check=True, cwd=unpacked, timeout=60)
            for name, expected in manifest["generated_sha256"].items():
                if hashlib.sha256((core / name).read_bytes()).hexdigest() != expected:
                    raise SystemExit(f"isolated extraction changed generated source: {name}")
            print("Isolated Project 3 proof audit and extraction passed without Project12 sources.")


if __name__ == "__main__":
    main()
