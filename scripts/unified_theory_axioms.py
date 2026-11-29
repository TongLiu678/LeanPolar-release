#!/usr/bin/env python3
"""Strict compiled-environment axiom audit; never infer coverage from regex names.

The audit imports *all* project modules, asks Lean for theorem/axiom constants
whose defining module is in that exact list, and records transitive axioms.
Only core axioms and exact native-decide compiler names in Examples are allowed.
This is a mechanical trust audit, not empirical or instrument validation.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = re.compile(r"_private\.LeanPolar\.Examples\.[A-Za-z0-9_.]+\.\d+\.[A-Za-z0-9_.]+\._native\.native_decide\.ax_[0-9]+_[0-9]+")
# Exact existing fixture compiler axioms, not a substring or namespace exemption.
# Any new compiler axiom requires explicit source review and allowlist revision.
NATIVE_AXIOMS = {
    "_private.LeanPolar.Examples.CovarianceConeCertificateChecks.0.LeanPolar.correlatedCovariance_posSemidef._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.FiniteHullMuellerSeparation.0.LeanPolar.Verification.FiniteHullMuellerSeparation.axisAlignedRectangle_checker_nonaccepts._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.FiniteHullMuellerSeparation.0.LeanPolar.Verification.FiniteHullMuellerSeparation.qwpAffineFamily_all_covarianceAdmissible._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.FiniteHullMuellerSeparation.0.LeanPolar.Verification.FiniteHullMuellerSeparation.qwpHull_nonempty_and_covarianceAdmissible._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.FiniteHullStokesChecks.0.LeanPolar.Examples.circularStokesHull_nonempty_and_physical._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.JonesCertificatePipelineChecks.0.LeanPolar.circularInteriorJonesCertificate_accepts._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.JonesFamilyCertificatePipelineChecks.0.LeanPolar.Verification.JonesQuarterWaveFamilyCertificateChecks.familyCertificate_accepts._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.JonesFamilyCertificatePipelineChecks.0.LeanPolar.Verification.JonesQuarterWaveFamilyCertificateChecks.minusCertificate_accepts._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.JonesFamilyCertificatePipelineChecks.0.LeanPolar.Verification.JonesQuarterWaveFamilyCertificateChecks.plusCertificate_accepts._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.MuellerIntervalLDLHChecks.0.LeanPolar.Verification.MuellerIntervalLDLHChecks.accepted_common_adapter_nonempty_and_sound._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.MuellerIntervalLDLHChecks.0.LeanPolar.Verification.MuellerIntervalLDLHChecks.negativeIntensityCertificate_rejected._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.MuellerIntervalLDLHChecks.0.LeanPolar.Verification.MuellerIntervalLDLHChecks.pureQuarterWaveBoundary_rejected_by_strict_pivots._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.Task13CMuellerZeroAwareChecks.0.LeanPolar.Verification.Task13CMuellerZeroAwareChecks.accepted_common_adapter_nonempty_and_sound._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.Task13CMuellerZeroAwareChecks.0.LeanPolar.Verification.Task13CMuellerZeroAwareChecks.allZero_checker_implies_covarianceAdmissible._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.UnitBoxMuellerCertificateChecks.0.LeanPolar.Verification.UnitBoxMuellerCertificateChecks.qwpUnitBoxCorner_valid._native.native_decide.ax_1_1",
    "_private.LeanPolar.Examples.UnitBoxMuellerCertificateChecks.0.LeanPolar.Verification.UnitBoxMuellerCertificateChecks.qwpUnitBoxCorner_valid._native.native_decide.ax_1_2",
}


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_files(root):
    paths = [Path("LeanPolar.lean"), *sorted(p.relative_to(root) for p in (root / "LeanPolar").rglob("*.lean"))]
    result = []
    for rel in paths:
        path = root / rel
        if any(p.is_symlink() for p in (path, *path.parents) if p != root.parent):
            raise ValueError(f"symlink in source path: {rel}")
        if not path.is_file():
            raise ValueError(f"missing source: {rel}")
        result.append({"path": rel.as_posix(), "sha256": digest(path.read_bytes())})
    if len(result) < 2:
        raise ValueError("empty project module closure")
    return result


def modules(files):
    names = [row["path"][:-5].replace("/", ".") for row in files]
    if any(not re.fullmatch(r"LeanPolar(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name) for name in names):
        raise ValueError("unsupported module identifier")
    return names


def source_hygiene(root):
    """Remove nested Lean comments and string literals, then reject proof escapes."""
    files = source_files(root)
    for row in files:
        text = (root / row["path"]).read_text(encoding="utf-8")
        clean, depth, quoted, i = [], 0, False, 0
        while i < len(text):
            pair = text[i:i + 2]
            if depth:
                if pair == "/-":
                    depth += 1
                    i += 2
                elif pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif quoted:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    quoted = False
                    i += 1
                else:
                    i += 1
            elif pair == "/-":
                depth = 1
                clean.append(" ")
                i += 2
            elif pair == "--":
                end = text.find("\n", i)
                i = len(text) if end < 0 else end
            elif text[i] == '"':
                quoted = True
                clean.append(" ")
                i += 1
            else:
                clean.append(text[i])
                i += 1
        if depth or quoted:
            raise ValueError(f"unterminated comment/string in {row['path']}")
        if re.search(r"(?<![A-Za-z0-9_'])\b(?:sorry|admit|axiom)\b", "".join(clean)):
            raise ValueError(f"forbidden proof placeholder or project axiom: {row['path']}")
    return {"status": "PASS", "scope": "LeanPolar.lean and every LeanPolar/**/*.lean; nested comments and strings excluded", "files": files}


def harness(module_names):
    imports = "\n".join(f"import all {name}" for name in module_names)
    selected = ", ".join(json.dumps(name) for name in module_names)
    return f'''module
import Lean
import Lean.Util.CollectAxioms
{imports}
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let selected : Array String := #[{selected}]
  let mut rows : Array Json := #[]
  let mut seen : Array String := #[]
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!.toString
      if selected.contains modName then
        if !seen.contains modName then seen := seen.push modName
        if info.isTheorem || (match info with | .axiomInfo _ => true | _ => false) then
          let axs ← collectAxioms name
          rows := rows.push (Json.mkObj [
            ("name", toJson name.toString),
            ("module", toJson modName),
            ("kind", toJson (if info.isTheorem then "theorem" else "axiom")),
            ("axioms", toJson (axs.map Name.toString))])
  let imported := env.header.moduleNames.map Name.toString
  let record := Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("modules", toJson (selected.filter imported.contains)),
    ("modules_with_constants", toJson seen),
    ("declarations", toJson rows)]
  liftIO <| IO.println ("LEANPOLAR_AXIOMS_JSON=" ++ record.compress)
'''


def parse_transcript(text, expected_modules):
    marker = "LEANPOLAR_AXIOMS_JSON="
    lines = [line[len(marker):] for line in text.splitlines() if line.startswith(marker)]
    if len(lines) != 1:
        raise ValueError("expected exactly one Lean audit JSON record")
    record = json.loads(lines[0], object_pairs_hook=_unique_object)
    if set(record) != {"schema_version", "modules", "modules_with_constants", "declarations"} or record["schema_version"] != 1:
        raise ValueError("unexpected Lean inventory schema")
    got = record["modules"]
    if not isinstance(got, list) or len(got) != len(set(got)) or set(got) != set(expected_modules):
        raise ValueError("compiled module coverage mismatch")
    rows = record["declarations"]
    if not isinstance(rows, list) or not rows:
        raise ValueError("empty compiled theorem inventory")
    names = set()
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"name", "module", "kind", "axioms"}:
            raise ValueError("malformed declaration row")
        if not isinstance(row["name"], str) or not row["name"] or row["name"] in names:
            raise ValueError("duplicate or invalid declaration")
        names.add(row["name"])
        if row["module"] not in expected_modules or row["kind"] not in {"theorem", "axiom"}:
            raise ValueError("unexpected declaration origin/kind")
        axioms = row["axioms"]
        if not isinstance(axioms, list) or any(not isinstance(x, str) or not x for x in axioms) or len(axioms) != len(set(axioms)):
            raise ValueError("invalid axiom list")
        unknown = [x for x in axioms if x not in STANDARD | NATIVE_AXIOMS]
        row["unexpected_axioms"] = unknown
        row["category"] = "standard" if set(axioms) <= STANDARD else "native_codegen_disclosed"
        row["allowed"] = not unknown and (row["kind"] == "theorem" or row["name"] in NATIVE_AXIOMS)
    record["declarations"] = sorted(rows, key=lambda x: x["name"])
    record["status"] = "PASS" if all(x["allowed"] for x in rows) else "FAIL"
    record["standard_axioms_allowlist"] = sorted(STANDARD)
    record["native_codegen_axioms_allowlist"] = sorted(NATIVE_AXIOMS)
    record["theorem_count"] = sum(x["kind"] == "theorem" for x in rows)
    return record


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def prepare_audit(root, output):
    root, output = root.resolve(), output.resolve()
    if output == root or root in output.parents:
        raise ValueError("audit output must be outside source")
    output.mkdir(parents=True, exist_ok=False)
    before = source_files(root)
    module_names = modules(before)
    code = output / "AllProjectAxioms.lean"
    code.write_text(harness(module_names), encoding="utf-8")
    (output / "modules.txt").write_text("\n".join(module_names) + "\n", encoding="utf-8")
    (output / "source-before.json").write_bytes(canonical(before))
    return before


def finish_audit(root, output, *, write_summary=True):
    root, output = root.resolve(), output.resolve()
    before = json.loads((output / "source-before.json").read_bytes(), object_pairs_hook=_unique_object)
    current = source_files(root)
    module_names = modules(current)
    if before != current:
        raise RuntimeError("source changed during theorem audit")
    if (output / "AllProjectAxioms.lean").read_bytes() != harness(module_names).encode():
        raise RuntimeError("audit harness differs from source-derived expected bytes")
    if (output / "modules.txt").read_bytes() != ("\n".join(module_names) + "\n").encode():
        raise RuntimeError("audit module list differs from source-derived expected bytes")
    raw = (output / "lean.log").read_bytes()
    record = parse_transcript(raw.decode("utf-8"), module_names)
    record.update(source_files=before, source_closure_sha256=digest(canonical(before)), transcript_sha256=digest(raw), coverage="all compiled project theorem/axiom constants, including retained private and generated constants; imported dependencies by transitive axioms")
    if write_summary:
        with (output / "summary.json").open("xb") as stream:
            stream.write(canonical(record))
    if record["status"] != "PASS":
        bad = [x["name"] for x in record["declarations"] if not x["allowed"]]
        raise RuntimeError(f"unapproved axioms: {bad[:8]}")
    return record


def audit(root, output, lake):
    root, output = root.resolve(), output.resolve()
    prepare_audit(root, output)
    code = output / "AllProjectAxioms.lean"
    proc = subprocess.run([str(lake), "env", "lean", str(code)], cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "lean.log").write_text(proc.stdout, encoding="utf-8")
    if proc.returncode != 0:
        raise RuntimeError(f"Lean axiom audit exit {proc.returncode}; see {output / 'lean.log'}")
    return finish_audit(root, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lake", type=Path, required=True)
    args = parser.parse_args()
    result = audit(args.root, args.output, args.lake)
    print(json.dumps({key: result[key] for key in ("status", "theorem_count", "source_closure_sha256")}, sort_keys=True))


if __name__ == "__main__":
    main()
