#!/usr/bin/env python3
"""Current-source manifest and compiled-audit replay; Python standard library only."""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from unified_theory_axioms import canonical, digest, source_files, source_hygiene, prepare_audit, finish_audit, _unique_object

SOURCE_COMMIT = "1b49aecddaab2f04bf6a8ab0f1c79a60764cab15"
SOURCE_TREE = "ad92ed0eb17909e92dd820e397d6744e088e5b39"
SOURCE_CLOSURE = "511226f50bcff4c2364b11f47168e5ead21f5eec679b4096238c20aeef4d967c"
STAGES = ("lake-version", "lean-version", "root-build", "all-build", "axiom-audit")

def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=_unique_object)

def safe_name(name):
    p = PurePosixPath(name)
    if not name or p.is_absolute() or "\\" in name or any(x in ("", ".", "..", ".git", ".lake", ".venv", "__pycache__", ".worktrees") for x in name.split("/")):
        raise ValueError("unsafe relative payload name")
    return name

def verify(root):
    m = read_json(root / "manifest.json")
    if m["source_commit"] != SOURCE_COMMIT or m["source_tree"] != SOURCE_TREE or m["source_closure_sha256"] != SOURCE_CLOSURE:
        raise ValueError("current source identity mismatch")
    expected = {"manifest.json"}
    for row in m["files"]:
        rel = safe_name(row["path"])
        if rel in expected:
            raise ValueError("duplicate manifest member")
        expected.add(rel)
        p = root / rel
        if p.is_symlink() or not p.is_file() or any(x.is_symlink() for x in p.parents if x != root.parent):
            raise ValueError("missing or symlinked payload")
        data = p.read_bytes()
        if digest(data) != row["sha256"] or len(data) != row["bytes"] or p.stat().st_mode & 0o777 != row["mode"]:
            raise ValueError("payload hash/size mismatch: " + rel)
    actual = set()
    for directory, dirs, files in os.walk(root, followlinks=False):
        rel = Path(directory).relative_to(root)
        if rel == Path(".") and ".lake" in dirs:
            dirs.remove(".lake")
        for name in dirs:
            p = Path(directory) / name
            safe_name((rel / name).as_posix())
            if p.is_symlink():
                raise ValueError("unexpected directory symlink")
        for name in files:
            actual.add((rel / name).as_posix())
    if actual != expected:
        raise ValueError("unexpected/missing payload files")
    source_hygiene(root)
    if digest(canonical(source_files(root))) != SOURCE_CLOSURE:
        raise ValueError("formal source closure mismatch")
    return m

def tracked_clean(directory):
    # Compare content/modes, not an unrefreshed cross-host stat cache. Do not
    # refresh or otherwise write the shared dependency repository's index.
    result = subprocess.run(["git", "-c", "diff.autoRefreshIndex=false", "-C", str(directory),
        "diff", "--no-ext-diff", "--no-textconv", "HEAD", "--"], stdout=subprocess.PIPE,
        env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"}, check=True)
    if result.stdout:
        raise ValueError("tracked dependency content/mode differs from HEAD")

def dependencies(root):
    lock = read_json(root / "lake-manifest.json")
    rows = []
    for p in lock["packages"]:
        name = p["name"].strip("«»")
        if not re.fullmatch(r"[A-Za-z0-9_-]+", name) or not re.fullmatch(r"[0-9a-f]{40}", p["rev"]):
            raise ValueError("invalid dependency pin")
        directory = root / ".lake/packages" / name
        rev = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
        if rev != p["rev"]:
            raise ValueError("dependency revision mismatch: " + name)
        tracked_clean(directory)
        rows.append({"name": name, "revision": rev, "public_origin": p["url"]})
    if len(rows) != 15 or len({x["name"] for x in rows}) != 15:
        raise ValueError("expected fifteen distinct dependency pins")
    return rows

def publish(path, record):
    with path.open("xb") as stream:
        stream.write(canonical(record))

def initialize(root, output):
    m = verify(root)
    if output == root or root in output.parents or (root / ".lake/build").exists():
        raise ValueError("use an external new output and fresh project build tree")
    deps = dependencies(root)
    output.mkdir(parents=True, exist_ok=False)
    prepare_audit(root, output / "axioms")
    publish(output / "source-before.json", source_files(root))
    publish(output / "dependencies-before.json", deps)
    publish(output / "prepare.json", {"source_commit": SOURCE_COMMIT, "source_tree": SOURCE_TREE,
        "source_closure_sha256": SOURCE_CLOSURE, "manifest_sha256": digest((root / "manifest.json").read_bytes()),
        "scientific_run_authorized": False, "formal_modules": len(source_files(root)),
        "payload_files": len(m["files"]), "command_stages": list(STAGES)})

def finish(root, output):
    verify(root)
    before = read_json(output / "prepare.json")
    if before["manifest_sha256"] != digest((root / "manifest.json").read_bytes()):
        raise ValueError("payload manifest changed during replay")
    for stage in STAGES:
        if (output / (stage + ".exit-code")).read_text().strip() != "0":
            raise ValueError("nonzero or missing native stage: " + stage)
    if "version 4.31.0" not in (output / "lean-version.log").read_text():
        raise ValueError("wrong Lean version")
    for stage in ("root-build", "all-build"):
        if "Build completed successfully" not in (output / (stage + ".log")).read_text():
            raise ValueError("missing successful build completion")
    if read_json(output / "source-before.json") != source_files(root):
        raise ValueError("formal source changed")
    deps = dependencies(root)
    if deps != read_json(output / "dependencies-before.json"):
        raise ValueError("dependency state changed")
    raw = (output / "axiom-audit.log").read_bytes()
    with (output / "axioms/lean.log").open("xb") as stream:
        stream.write(raw)
    audit = finish_audit(root, output / "axioms")
    if audit["theorem_count"] != 2615 or audit["source_closure_sha256"] != SOURCE_CLOSURE:
        raise ValueError("current compiled inventory identity mismatch")
    publish(output / "source-after.json", source_files(root))
    publish(output / "dependencies-after.json", deps)
    names = ["prepare.json", "source-before.json", "source-after.json", "dependencies-before.json", "dependencies-after.json", "axioms/AllProjectAxioms.lean", "axioms/modules.txt", "axioms/source-before.json", "axioms/lean.log", "axioms/summary.json"]
    names += [s + suffix for s in STAGES for suffix in (".log", ".exit-code")]
    result = {"schema_version": 1, "status": "PASS", "scope": "current-source clean full build and compiled-declaration audit; not empirical validation",
        "source_commit": SOURCE_COMMIT, "source_tree": SOURCE_TREE, "source_closure_sha256": SOURCE_CLOSURE,
        "manifest_sha256": before["manifest_sha256"], "formal_modules": len(audit["modules"]),
        "theorem_count": audit["theorem_count"], "declaration_categories": dict(collections.Counter(x["kind"] + ":" + x["category"] for x in audit["declarations"])),
        "unexpected_axioms": sum(len(x["unexpected_axioms"]) for x in audit["declarations"]),
        "dependencies": deps, "source_unchanged": True, "dependencies_unchanged": True,
        "compiled_inventory_sha256": digest(canonical(audit["declarations"])),
        "axiom_summary_sha256": digest((output / "axioms/summary.json").read_bytes()),
        "scientific_run_authorized": False, "task13d_decision": "deferred",
        "evidence_sha256": {name: digest((output / name).read_bytes()) for name in names}}
    publish(output / "receipt.json", result)
    print(json.dumps({k: result[k] for k in ("status", "theorem_count", "unexpected_axioms", "source_closure_sha256")}))

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=("verify", "prepare", "finish"))
    p.add_argument("--root", type=Path, required=True)
    p.add_argument("--output", type=Path)
    a = p.parse_args(); root = a.root.resolve()
    if a.phase == "verify":
        verify(root); print("CURRENT_SOURCE_MANIFEST_VERIFIED")
    else:
        if a.output is None: p.error("--output is required")
        (initialize if a.phase == "prepare" else finish)(root, a.output.resolve())

if __name__ == "__main__":
    main()
