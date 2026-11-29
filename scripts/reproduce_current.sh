#!/usr/bin/env bash
# Portable current-source replay. Python helper processes never launch Lean.
set -Eeuo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
OUTPUT="${1:?usage: bash scripts/reproduce_current.sh NEW_EXTERNAL_OUTPUT}"
PYTHON="${PYTHON:-python3}"
LAKE="${LAKE:-lake}"
LEAN="${LEAN:-lean}"
export PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_SYSROOT LD_PRELOAD LD_LIBRARY_PATH
cd "$ROOT"
"$PYTHON" scripts/current_replay.py verify --root "$ROOT"
# Explicit optional dependency acquisition; never used by the offline producer replay.
if [[ "${FETCH_PINNED_DEPENDENCIES:-0}" == 1 ]]; then
  "$LAKE" env "$LEAN" --version
  "$PYTHON" scripts/current_replay.py verify --root "$ROOT"
fi
"$PYTHON" scripts/current_replay.py prepare --root "$ROOT" --output "$OUTPUT"
OUTPUT="$(cd "$OUTPUT" && pwd -P)"
run_stage() {
  local stage="$1" rc
  shift
  if "$@" >"$OUTPUT/$stage.log" 2>&1; then rc=0; else rc=$?; fi
  printf '%s\n' "$rc" >"$OUTPUT/$stage.exit-code"
  printf 'stage=%s exit=%s\n' "$stage" "$rc"
  if [[ "$rc" != 0 ]]; then return "$rc"; fi
}
run_stage lake-version "$LAKE" --version
run_stage lean-version "$LEAN" --version
run_stage root-build "$LAKE" build
mapfile -t modules < "$OUTPUT/axioms/modules.txt"
run_stage all-build "$LAKE" build "${modules[@]}"
run_stage axiom-audit "$LAKE" env "$LEAN" "$OUTPUT/axioms/AllProjectAxioms.lean"
"$PYTHON" scripts/current_replay.py finish --root "$ROOT" --output "$OUTPUT"
