#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
[[ -d "$HOME/.elan/bin" ]] && export PATH="$HOME/.elan/bin:$PATH"
unset LEAN_PATH
[[ -d "$ROOT/OAI" ]] || { echo "ERROR: OAI/ not found. Run ./scripts/setup.sh first." >&2; exit 1; }
lean --version | grep -q 'version 4\.34\.1' || { echo "ERROR: Expected Lean 4.34.1" >&2; exit 1; }

if grep -rnE '\b(sorry|axiom|native_decide)\b' TwoBand/ --exclude='CoreAudit.lean'; then
  echo "ERROR: Forbidden keyword found!" >&2; exit 1
fi
lake build TwoBand.CoreAll TwoBand.CoreAudit
lake env lean -DautoImplicit=false TwoBand/CoreAudit.lean
echo "TWOBAND CORE CHECKS PASSED."
