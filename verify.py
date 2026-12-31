#!/usr/bin/env python3
"""Build the formalization, check its exported dependencies and replay them in Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".replay"
PACKAGES = ROOT / ".lake" / "packages"
STANDARD = {"Classical.choice", "propext", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(2**20), b""):
            result.update(block)
    return result.hexdigest()


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def build(use_cache):
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
            "Expected the Lean 4.35.0 toolchain.")
    version = run("lean", "--version", text=True, capture_output=True).stdout.strip()
    require(re.search(r"\bversion 4\.35\.0[, )]", version), f"Unexpected toolchain {version}")
    print(version, flush=True)
    sources = list(ROOT.glob("*.lean"))
    upstream = PACKAGES / "ErdosHajnal/erdos-hajnal/lean"
    sources.extend(upstream / name for name in json.loads((ROOT / "upstream-sha256.json").read_text()))
    imports = {m for p in sources if p.is_file()
               for m in re.findall(r"^(?:public )?import (Mathlib[\w.]+)", p.read_text(), re.M)}
    mathlib = PACKAGES / "mathlib/.lake/build/lib/lean"
    if use_cache and any(not mathlib.joinpath(*m.split(".")).with_suffix(".olean").exists()
                         for m in imports):
        print("Fetching Mathlib's precompiled files.", flush=True)
        try:
            run("lake", "exe", "cache", "get")
        except subprocess.CalledProcessError:
            print("The cache download failed. Lake will try building missing modules from source.",
                  file=sys.stderr, flush=True)
    print("Building the proofs and all diagnostic modules.", flush=True)
    with (WORK / "build.log").open("w", encoding="utf-8") as log:
        process = subprocess.Popen(["lake", "build"], cwd=ROOT, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        for line in process.stdout:
            log.write(line)
            if (line.startswith(("error", "warning", "✖", "Build completed"))
                    or any(x in line for x in ("Built Proof", "Built Joint", "Verified 80 theorem",
                                                "Compared 140 definitions"))):
                print(line.rstrip(), flush=True)
        require(process.wait() == 0, "Build failed. See .replay/build.log.")
    local = ROOT / ".lake/build/lib/lean"
    for path in ROOT.glob("*.lean"):
        require((local / (path.stem + ".olean")).exists(), f"Missing build output for {path.name}")
    source = PACKAGES / "ErdosHajnal/erdos-hajnal/lean"
    hashes = json.loads((ROOT / "upstream-sha256.json").read_text())
    require(len(hashes) == 39, "Unexpected six-cycle source count.")
    for name, value in hashes.items():
        require(digest(source / name) == value, f"Changed upstream file {name}")
    print("All 39 upstream source hashes agree.", flush=True)


def inventory(export, roots):
    names = {0: ""}
    found = set()
    axioms = set()
    required = set(roots)
    statements = set(roots[:160] + roots[-3:])
    tags = [b'"in":', b'"axiom":', b'"thm":', b'"def":', b'"opaque":', b'"inductive":']
    with export.open("rb") as stream:
        for line in stream:
            if not any(t in line for t in tags):
                continue
            row = json.loads(line)
            if "in" in row:
                entry = row.get("str", row.get("num"))
                prefix = names[entry["pre"]]
                part = str(entry.get("str", entry.get("i")))
                names[row["in"]] = prefix + "." + part if prefix else part
            entries = [(k, row[k]) for k in ("axiom", "thm", "def", "opaque")
                       if isinstance(row.get(k), dict)]
            if "inductive" in row:
                for k in ("types", "ctors", "recs"):
                    entries.extend((k, e) for e in row["inductive"][k])
            for kind, entry in entries:
                name = names[entry["name"]]
                require(not entry.get("isUnsafe") and entry.get("safety") != "unsafe",
                        f"Unsafe dependency {name}")
                if kind == "axiom":
                    axioms.add(name)
                if name in statements:
                    require(kind == "thm", f"Expected theorem {name}")
                if name in required:
                    found.add(name)
    require(found == required, f"Missing roots {sorted(required - found)}")
    require(axioms == STANDARD, f"Unexpected axiom set {sorted(axioms)}")
    print(f"Found all {len(found)} requested declarations. Axioms {sorted(axioms)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-cache", action="store_true", help="Skip downloading the Mathlib cache")
    parser.add_argument("--paper", type=Path, help="Also check a local copy of main.tex by SHA-256")
    args = parser.parse_args()
    if args.paper:
        versions = json.loads((ROOT / "manuscripts.json").read_text())
        paper_hash = digest(args.paper)
        version = next((k for k, h in versions.items() if h == paper_hash), None)
        require(version is not None, "This TeX source differs from every recorded version.")
        print(f"Matched manuscript {version}", flush=True)
    WORK.mkdir(exist_ok=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    os.environ["LAKE_ARTIFACT_CACHE"] = "false"
    build(not args.no_cache)
    roots = (ROOT / "roots.txt").read_text().splitlines()
    index = (ROOT / "AllResults.lean").read_text()
    results = re.findall(r"^#print axioms SixVertexEH\.(\w+)", index, re.M)
    defs = re.findall(r"^#check SixVertexEH\.([\w.]+)", index, re.M)
    tests = ["primeSix_of_vectors", "cliqueNum_le_embedding", "homNum_le_embedding"]
    expected = results + ["OriginalStatements." + n for n in results] + defs + tests
    require(len(results) == 80 and len(defs) == 140 and len(set(roots)) == 303,
            "Unexpected result or definition count.")
    require(roots == ["SixVertexEH." + n for n in expected], "Export list differs from the index.")
    bin_dir = Path(run("lake", "env", "lean", "--print-prefix",
                       capture_output=True, text=True).stdout.strip()) / "bin"
    path = WORK / "candidate.jsonl"
    print("Exporting the declarations and their dependencies.", flush=True)
    with path.open("wb") as f:
        run("lake", "env", bin_dir / "leanexport", "StatementCheck", "BoundaryChecks", "--",
            *roots, stdout=f)
    inventory(path, roots)
    print("Replaying the export in an empty Lean kernel environment.", flush=True)
    run(bin_dir / "leanchecker", "--from-export", path)
    path.replace(WORK / "checked.jsonl")
    print("Verified 75 numbered results, five further claims, and 140 declarations.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
