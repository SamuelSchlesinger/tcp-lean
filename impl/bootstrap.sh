#!/usr/bin/env bash
# First-time bootstrap: build vendor Rust tools and symlink bv-smt where the
# bv_smt tactic expects it for `cd impl && lake build`. Run `rustup` via the
# top-level `rust-toolchain.toml` (auto-installs 1.98.1 + aarch64 targets).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
(cd "$ROOT/vendor/arm64-semantics/tools" && \
  cargo build --release -p bv-smt -p rust-obj2lean -p arm64-decompile)
mkdir -p "$ROOT/impl/.lake/build/bin"
ln -sfn "$ROOT/vendor/arm64-semantics/tools/target/release/bv-smt" \
  "$ROOT/impl/.lake/build/bin/bv-smt"
echo "Bootstrap done. Now: cd impl && lake build (first build ~25 min for ProofLib)."
