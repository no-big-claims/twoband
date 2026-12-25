#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
OAI_COMMIT="25d68c071b4859f800ddbe07a3d51f37830104d2"

if [[ -n "${OAI_MATH_DIR:-}" ]]; then
  HAVE="$(git -C "$OAI_MATH_DIR" rev-parse HEAD 2>/dev/null || echo none)"
  [[ "$HAVE" == "$OAI_COMMIT" ]] || { echo "ERROR: OAI_MATH_DIR at $HAVE, expected $OAI_COMMIT" >&2; exit 1; }
  ln -sfn "$OAI_MATH_DIR/lean/OAI" "$ROOT/OAI"
else
  if [[ ! -d "$ROOT/.oai-math/.git" ]]; then
    git clone --filter=blob:none --no-checkout https://github.com/openai/math.git "$ROOT/.oai-math"
    git -C "$ROOT/.oai-math" sparse-checkout init --cone
    git -C "$ROOT/.oai-math" sparse-checkout set lean/OAI
  fi
  git -C "$ROOT/.oai-math" fetch --depth 1 origin "$OAI_COMMIT" 2>/dev/null || true
  git -C "$ROOT/.oai-math" checkout "$OAI_COMMIT"
  ln -sfn "$ROOT/.oai-math/lean/OAI" "$ROOT/OAI"
fi

[[ -d "$HOME/.elan/bin" ]] && export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
echo "Setup complete. Run ./scripts/verify.sh to build and audit."
