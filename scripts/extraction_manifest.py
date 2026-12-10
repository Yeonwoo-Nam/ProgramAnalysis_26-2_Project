#!/usr/bin/env python3
"""Reject unresolved extraction axioms and record generated-source provenance."""
import hashlib
import json
from pathlib import Path
import subprocess
from rocq_dependencies import extraction_sources

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "watercheck" / "verified_core"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    generated = [OUTPUT / f"{module}.{extension}"
                 for module in ("binary_int", "verified_core")
                 for extension in ("ml", "mli")]
    for path in generated:
        if "AXIOM TO BE REALIZED" in path.read_text():
            raise SystemExit(f"Unresolved informative axiom in {path}")
    rocq_sources = extraction_sources()
    sources = [ROOT / p for p in rocq_sources]
    sources += sorted((ROOT / "src/Project3/Examples").glob("*.v"))
    for directory in ["watercheck/lib", "watercheck/bin", "watercheck/tests", "scripts", "tests"]:
        sources += sorted(p for p in (ROOT / directory).iterdir()
                          if p.is_file() and (p.suffix in {".ml", ".mly", ".mll", ".py"} or p.name=="dune"))
    sources += [ROOT / "Makefile", ROOT / "watercheck/dune-project", ROOT / "watercheck/watercheck.opam",
                OUTPUT / "dune", OUTPUT / "int_runtime.ml", OUTPUT / "int_runtime.mli", OUTPUT / "uint63.ml"]
    switch = str(ROOT / "watercheck")
    manifest = {
        "rocq": subprocess.check_output(["coqc", "--version"], text=True).strip(),
        "source_sha256": {str(p.relative_to(ROOT)): digest(p) for p in sources},
        "generated_sha256": {p.name: digest(p) for p in generated},
        "extraction_entry": "extraction/ExtractWatercheck.v",
        "extraction_rocq_sources": rocq_sources,
        "rocq_layout": {"src/Common": "shared constructive arithmetic",
                        "src/Project3": "analyzer, soundness proofs, and regressions",
                        "src/Project12": "legacy specification/proofs; excluded from extraction"},
        "arithmetic_mapping": "Checked Sint63 operations with extracted exact binary fallback",
        "source_integer_semantics": "mathematical integers for Project 4 analysis; explicit signed wrapping for Project 3",
        "ocaml": subprocess.check_output(["opam", "exec", f"--switch={switch}", "--", "ocamlc", "-version"], text=True).strip(),
        "dune": subprocess.check_output(["opam", "exec", f"--switch={switch}", "--", "dune", "--version"], text=True).strip(),
        "generated_review": {needle: sum(p.read_text().count(needle) for p in generated)
                             for needle in ["AXIOM TO BE REALIZED", "Obj.magic", "assert false"]},
        "trusted_source_boundary": ["watercheck/lib/lexer.mll", "watercheck/lib/parser.mly",
                                    "watercheck/lib/syntax.ml", "watercheck/lib/verified_bridge.ml",
                                    "watercheck/bin/main.ml", "watercheck/verified_core/int_runtime.ml",
                                    "watercheck/verified_core/uint63.ml"],
    }
    (OUTPUT / "provenance.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("Extraction checked: no unresolved informative axioms; provenance recorded.")


if __name__ == "__main__":
    main()
