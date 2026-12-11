#!/usr/bin/env bash
# Regenerates Generated/{Atoms,Exec}.lean (Rust -> Lean decompile) and codes.rs (Lean -> Rust api).
# There is no circularity: codes.rs/api are gated behind a cargo feature disabled for verified build.sh.
# Prerequisites: ~/.elan/bin and ~/.cargo/bin on PATH, zig on PATH (for obj2lean's CC probe),
# and vendor tools built (see impl/bootstrap.sh).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TOOLS="$ROOT/vendor/arm64-semantics/tools/target/release"

echo "[1/3] Compiling tcprs (no api) and extracting atoms..."
(cd "$ROOT/vendor/arm64-semantics" && "$TOOLS/rust-obj2lean" \
  --config ../../impl/rust/build/translation.toml \
  --out-dir ../../impl/rust/build)

echo "[2/3] Decompiling tcp_exec (fn + pure + high)..."
TMP="$(mktemp)"
trap 'rm -f "$TMP"' EXIT
"$TOOLS/arm64-decompile" \
  --mode fn \
  --atoms "$ROOT/impl/TcpImpl/Generated/Atoms.lean" \
  --atom tcp_exec \
  --atom-import TcpImpl.Generated.Atoms \
  --namespace TcpImpl.Generated.Exec \
  --fn-name tcpExec \
  --no-dwarf --emit-pure --emit-high --max-block-insns 0 \
  > "$TMP"

# The auto-generated HighLoop/forRange wrappers have an unproved ofNat step lemma on our
# 4 sequential loops; tcpExecHighFuel and tcpExecHigh_eq_pure do not depend on them and
# ExecProof reasons by direct fuel/rem induction over tcpExecHighFuelBlk*.
python3 - "$TMP" "$ROOT/impl/TcpImpl/Generated/Exec.lean" <<'PY'
import sys, pathlib
lines = open(sys.argv[1]).readlines()
start = next(i for i, l in enumerate(lines) if "Structured `VDec.High.whileFuel`" in l)
end = next(i for i, l in enumerate(lines) if i > start and "def tcpExecHighFuelBlk" in l)
out = "".join(lines[:start] + lines[end:])
dst = pathlib.Path(sys.argv[2])
if dst.exists() and dst.read_text() == out:
    print(f"Exec.lean up to date (stripped lines {start+1}..{end})")
else:
    dst.write_text(out)
    print(f"Exec.lean written (stripped lines {start+1}..{end})")
PY
rm "$TMP"

echo "[3/3] Building impl and generating bytecode tables from Lean wrappers..."
(cd "$ROOT/impl" && lake build && lake env lean --run scripts/GenCodes.lean > rust/src/codes.rs)
echo "Done."
