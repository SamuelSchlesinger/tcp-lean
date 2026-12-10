#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically stage the AArch64 outline-atomics and CPU-feature constructor objects from
# the Rust 1.98.1 `aarch64-unknown-linux-musl` `libcompiler_builtins-*.rlib` into
# `build/libcompiler_builtins_aarch64.a`.

set -eu
export LC_ALL=C

RUSTC_BIN="${RUSTC:-rustc}"
LLVM_AR_BIN="${LLVM_AR:-llvm-ar}"

if "$RUSTC_BIN" +1.98.1 --version >/dev/null 2>&1; then
  SYSROOT="$("$RUSTC_BIN" +1.98.1 --print sysroot)"
  HOST_TRIPLE="$("$RUSTC_BIN" +1.98.1 -vV | sed -n 's/^host: //p')"
else
  SYSROOT="$("$RUSTC_BIN" --print sysroot)"
  HOST_TRIPLE="$("$RUSTC_BIN" -vV | sed -n 's/^host: //p')"
fi
RUST_LLVM_BIN="$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin"
if ! command -v "$LLVM_AR_BIN" >/dev/null 2>&1 && [ -x "$RUST_LLVM_BIN/llvm-ar" ]; then
  LLVM_AR_BIN="$RUST_LLVM_BIN/llvm-ar"
fi

LIBDIR="$SYSROOT/lib/rustlib/aarch64-unknown-linux-musl/lib"
CB_RLIB=""
for f in "$LIBDIR"/libcompiler_builtins-*.rlib; do
  if [ -f "$f" ]; then
    CB_RLIB="$f"
    break
  fi
done

if [ -z "$CB_RLIB" ]; then
  echo "error: missing libcompiler_builtins-*.rlib under $LIBDIR" >&2
  exit 1
fi

mkdir -p build
stage_dir="$(TMPDIR="${TMPDIR:-$PWD/build}" mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

mkdir -p "$stage_dir/work" "$stage_dir/objs"
members="$("$LLVM_AR_BIN" t "$CB_RLIB")"

extract_suffix() {
  suffix="$1"
  out_name="$2"
  match=""
  for m in $members; do
    case "$m" in
      *"$suffix")
        match="$m"
        break
        ;;
    esac
  done
  if [ -z "$match" ]; then
    echo "error: member matching *$suffix not found in $CB_RLIB" >&2
    exit 1
  fi
  (
    cd "$stage_dir/work"
    "$LLVM_AR_BIN" x "$CB_RLIB" "$match"
    mv "$match" "$stage_dir/objs/$out_name"
  )
}

extract_suffix "-lse_cas4_acq.o" "cb_lse_cas4_acq.o"
extract_suffix "-lse_cas8_relax.o" "cb_lse_cas8_relax.o"
extract_suffix "-lse_cas8_acq.o" "cb_lse_cas8_acq.o"
extract_suffix "-lse_swp4_rel.o" "cb_lse_swp4_rel.o"
extract_suffix "-aarch64.o" "cb_aarch64_cpu_features.o"

mkdir -p build
rm -f "build/.libcompiler_builtins_aarch64.a.$$"
"$LLVM_AR_BIN" rcsD "build/.libcompiler_builtins_aarch64.a.$$" \
  "$stage_dir/objs/cb_lse_cas4_acq.o" \
  "$stage_dir/objs/cb_lse_cas8_relax.o" \
  "$stage_dir/objs/cb_lse_cas8_acq.o" \
  "$stage_dir/objs/cb_lse_swp4_rel.o" \
  "$stage_dir/objs/cb_aarch64_cpu_features.o"
mv -f "build/.libcompiler_builtins_aarch64.a.$$" build/libcompiler_builtins_aarch64.a
