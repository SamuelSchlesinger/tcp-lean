#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Out-of-source object builder for `CaseStudies/Hashbrown` (`rust-obj2lean`).
# Copies `../../Implementation/` into a local staging directory under `build/` (leaving
# `Implementation/` untouched), links `vendor/hashbrown` to `third_party/hashbrown-0.17.1`,
# compiles `hashbrown-cli` with `-C save-temps` on Rust 1.98.1 (`aarch64-unknown-linux-musl`),
# verifies the linked ELF matches `Implementation/hashbrown_cli.elf` byte-for-byte, and packs
# `hashbrown.o`, `hashbrown_verified.o`, `hashbrown_cli_bin.o`, and `hashbrown_cli_alloc_shim.o`
# into `build/libhashbrown_cli_crate.a`.

set -eu
export LC_ALL=C

CARGO_BIN="${CARGO:-cargo}"
RUSTC_BIN="${RUSTC:-rustc}"
LLVM_AR_BIN="${LLVM_AR:-llvm-ar}"
if ! command -v "$LLVM_AR_BIN" >/dev/null 2>&1; then
  if "$RUSTC_BIN" +1.98.1 --version >/dev/null 2>&1; then
    SYSROOT="$("$RUSTC_BIN" +1.98.1 --print sysroot)"
    HOST_TRIPLE="$("$RUSTC_BIN" +1.98.1 -vV | sed -n 's/^host: //p')"
  else
    SYSROOT="$("$RUSTC_BIN" --print sysroot)"
    HOST_TRIPLE="$("$RUSTC_BIN" -vV | sed -n 's/^host: //p')"
  fi
  if [ -x "$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin/llvm-ar" ]; then
    LLVM_AR_BIN="$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin/llvm-ar"
  fi
fi
IMPL_DIR="../../Implementation"
REPO_ROOT="$(cd ../../../.. && pwd)"
HASHBROWN_UPSTREAM="${HASHBROWN_SRC:-$REPO_ROOT/third_party/hashbrown-0.17.1}"

mkdir -p build/stage
stage_dir="$(mktemp -d build/stage/work.XXXXXX)"
stage_abs="$(cd "$stage_dir" && pwd)"
trap 'rm -rf "$stage_abs"' EXIT

mkdir -p "$stage_abs/work/vendor"
cp "$IMPL_DIR/Cargo.toml" "$IMPL_DIR/Cargo.lock" "$IMPL_DIR/build.rs" "$stage_abs/work/"
cp -R "$IMPL_DIR/src" "$IMPL_DIR/.cargo" "$stage_abs/work/"
ln -s "$HASHBROWN_UPSTREAM" "$stage_abs/work/vendor/hashbrown"

(
  cd "$stage_abs/work"
  if "$CARGO_BIN" +1.98.1 --version >/dev/null 2>&1; then
    "$CARGO_BIN" +1.98.1 rustc --release --locked --bin hashbrown-cli \
      --target aarch64-unknown-linux-musl -- -C save-temps
  else
    "$CARGO_BIN" rustc --release --locked --bin hashbrown-cli \
      --target aarch64-unknown-linux-musl -- -C save-temps
  fi
)

built_elf="$stage_abs/work/target/aarch64-unknown-linux-musl/release/hashbrown-cli"
if [ "${RUST_OBJ2LEAN_PERTURB_BYTES:-0}" = "0" ] && [ -f "$IMPL_DIR/hashbrown_cli.elf" ]; then
  if ! cmp -s "$built_elf" "$IMPL_DIR/hashbrown_cli.elf"; then
    echo "error: out-of-source build differs from $IMPL_DIR/hashbrown_cli.elf" >&2
    exit 1
  fi
fi

deps_dir="$stage_abs/work/target/aarch64-unknown-linux-musl/release/deps"
mkdir -p "$stage_abs/objs"

extract_rlib_obj() {
  rlib_glob="$1"
  out_name="$2"
  rlib_file=""
  for f in "$deps_dir"/$rlib_glob; do
    if [ -f "$f" ]; then
      rlib_file="$f"
      break
    fi
  done
  if [ -z "$rlib_file" ]; then
    echo "error: missing $rlib_glob in $deps_dir" >&2
    exit 1
  fi
  rlib_member=""
  for m in $("$LLVM_AR_BIN" t "$rlib_file"); do
    case "$m" in
      *.o)
        rlib_member="$m"
        break
        ;;
    esac
  done
  if [ -z "$rlib_member" ]; then
    echo "error: no .o member in $rlib_file" >&2
    exit 1
  fi
  (
    cd "$stage_abs/objs"
    "$LLVM_AR_BIN" x "$rlib_file" "$rlib_member"
    mv "$rlib_member" "$out_name"
  )
}

extract_rlib_obj "libhashbrown-*.rlib" "hashbrown.o"
extract_rlib_obj "libhashbrown_verified-*.rlib" "hashbrown_verified.o"

bin_obj=""
for f in "$deps_dir"/hashbrown_cli-*-cgu.0.rcgu.o; do
  if [ -f "$f" ]; then
    bin_obj="$f"
    break
  fi
done
if [ -z "$bin_obj" ]; then
  echo "error: missing hashbrown_cli-*-cgu.0.rcgu.o in $deps_dir" >&2
  exit 1
fi
cp "$bin_obj" "$stage_abs/objs/hashbrown_cli_bin.o"

shim_obj=""
for f in "$deps_dir"/hashbrown_cli-*.rcgu.o; do
  if [ -f "$f" ] && [ "$f" != "$bin_obj" ]; then
    shim_obj="$f"
    break
  fi
done
if [ -z "$shim_obj" ]; then
  echo "error: missing allocator-shim hashbrown_cli-*.rcgu.o in $deps_dir" >&2
  exit 1
fi
cp "$shim_obj" "$stage_abs/objs/hashbrown_cli_alloc_shim.o"

mkdir -p build
rm -f build/libhashbrown_cli_crate.a
"$LLVM_AR_BIN" rcsD build/libhashbrown_cli_crate.a \
  "$stage_abs/objs/hashbrown.o" \
  "$stage_abs/objs/hashbrown_verified.o" \
  "$stage_abs/objs/hashbrown_cli_bin.o" \
  "$stage_abs/objs/hashbrown_cli_alloc_shim.o"
