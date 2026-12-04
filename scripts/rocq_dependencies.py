#!/usr/bin/env python3
"""Compute extraction's actual Rocq file closure and reject Project 1/2 imports."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ENTRY = "extraction/ExtractWatercheck.v"


def extraction_sources():
    sources = sorted(str(p.relative_to(ROOT)) for directory in ["src/Common", "src/Project3"]
                     for p in (ROOT / directory).rglob("*.v"))
    output = subprocess.check_output(
        ["coqdep", "-R", "src", "DAnalyzer", *sources, ENTRY], cwd=ROOT, text=True)
    graph = {}
    for line in output.splitlines():
        targets, separator, dependencies = line.partition(": ")
        if not separator:
            continue
        first = targets.split()[0]
        if not first.endswith(".vo"):
            continue
        graph[first[:-3] + ".v"] = {
            p[:-3] + ".v" for p in dependencies.split()
            if p.endswith(".vo") and p.startswith(("src/", "extraction/"))}
    closure = set()

    def visit(source):
        if source in closure:
            return
        if not source.startswith(("src/Common/", "src/Project3/", "extraction/")):
            raise RuntimeError(f"extraction imports a theory outside Common/Project3: {source}")
        if source not in graph:
            raise RuntimeError(f"missing coqdep entry for {source}")
        closure.add(source)
        for dependency in graph[source]:
            if source.startswith("src/Common/") and not dependency.startswith("src/Common/"):
                raise RuntimeError(f"shared arithmetic imports project-specific code: {source} -> {dependency}")
            visit(dependency)

    visit(ENTRY)
    return sorted(closure)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    sources = extraction_sources()
    if args.check:
        print(f"Extraction dependency check passed: {len(sources)} theories; no Project12 dependency.")
    else:
        print(json.dumps(sources, indent=2))


if __name__ == "__main__":
    main()
