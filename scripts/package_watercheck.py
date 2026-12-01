#!/usr/bin/env python3
"""Package the fresh extracted sources, plus their proofs and build instructions."""
import hashlib
import json
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    generated = ROOT / "watercheck/verified_core"
    manifest = json.loads((generated / "provenance.json").read_text())
    for name, expected in manifest["generated_sha256"].items():
        actual = hashlib.sha256((generated / name).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"stale extraction: {name}; run make watercheck-package")
    for name, expected in manifest["source_sha256"].items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"source changed since extraction: {name}")
    files = [ROOT / "Makefile", ROOT / "README.md"]
    for directory in ["watercheck", "src/Common", "src/Project3", "extraction", "scripts", "tests", "doc/project3"]:
        files.extend(p for p in (ROOT / directory).rglob("*") if p.is_file()
                     and not any(x in {"_opam", "_build", "__pycache__"} for x in p.relative_to(ROOT).parts)
                     and (p.suffix in {".v", ".ml", ".mli", ".mly", ".mll", ".md", ".d", ".json", ".py", ".opam"}
                          or p.name in {"dune", "dune-project"}))
    dest = ROOT / "_build/watercheck-source.tar.gz"
    dest.parent.mkdir(exist_ok=True)
    with tarfile.open(dest, "w:gz") as archive:
        for path in sorted(set(files)):
            archive.add(path, arcname=Path("watercheck-source") / path.relative_to(ROOT))
    print(dest)


if __name__ == "__main__":
    main()
