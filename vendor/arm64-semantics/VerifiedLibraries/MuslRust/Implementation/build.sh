#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically stage the Rust 1.98.1 aarch64-unknown-linux-musl self-contained CRT objects
# (`crt1.o`, `crti.o`, `crtbegin.o`, `crtend.o`, `crtn.o`) and non-allocator musl `libc.a` members
# (with `vmlock.lo`'s `__vm_wait` redefined to `__vmlock_unused_vm_wait`, matching single-threaded
# `musl_vmlock_free` linking) into `build/libmusl_rust_runtime.a`.

set -eu
export LC_ALL=C

RUSTC_BIN="${RUSTC:-rustc}"
OBJCOPY_BIN="${OBJCOPY:-llvm-objcopy}"
LLVM_AR_BIN="${LLVM_AR:-llvm-ar}"

if "$RUSTC_BIN" +1.98.1 --version >/dev/null 2>&1; then
  SYSROOT="$("$RUSTC_BIN" +1.98.1 --print sysroot)"
  HOST_TRIPLE="$("$RUSTC_BIN" +1.98.1 -vV | sed -n 's/^host: //p')"
else
  SYSROOT="$("$RUSTC_BIN" --print sysroot)"
  HOST_TRIPLE="$("$RUSTC_BIN" -vV | sed -n 's/^host: //p')"
fi
RUST_LLVM_BIN="$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin"
if ! command -v "$OBJCOPY_BIN" >/dev/null 2>&1 && [ -x "$RUST_LLVM_BIN/llvm-objcopy" ]; then
  OBJCOPY_BIN="$RUST_LLVM_BIN/llvm-objcopy"
fi
if ! command -v "$LLVM_AR_BIN" >/dev/null 2>&1 && [ -x "$RUST_LLVM_BIN/llvm-ar" ]; then
  LLVM_AR_BIN="$RUST_LLVM_BIN/llvm-ar"
fi

SELF_CONTAINED="$SYSROOT/lib/rustlib/aarch64-unknown-linux-musl/lib/self-contained"
if [ ! -f "$SELF_CONTAINED/libc.a" ]; then
  echo "error: missing $SELF_CONTAINED/libc.a (install rustup target aarch64-unknown-linux-musl for 1.98.1)" >&2
  exit 1
fi

mkdir -p build
stage_dir="$(TMPDIR="${TMPDIR:-$PWD/build}" mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

cp "$SELF_CONTAINED/libc.a" "$stage_dir/libc.a"
chmod u+w "$stage_dir/libc.a"
(
  cd "$stage_dir"
  "$LLVM_AR_BIN" x "$stage_dir/libc.a" vmlock.lo
  "$OBJCOPY_BIN" --redefine-sym __vm_wait=__vmlock_unused_vm_wait "$stage_dir/vmlock.lo"
  "$LLVM_AR_BIN" rcsD "$stage_dir/libc.a" "$stage_dir/vmlock.lo"
)

mkdir -p "$stage_dir/crt" "$stage_dir/members"
crt_objs="crt1.o crti.o crtbegin.o crtend.o crtn.o"
for c in $crt_objs; do
  cp "$SELF_CONTAINED/$c" "$stage_dir/crt/$c"
done

musl_members="sysconf.lo __environ.lo __init_tls.lo __libc_start_main.lo __errno_location.lo _Exit.lo exit.lo defsysinfo.lo libc.lo syscall_ret.lo getauxval.lo syscall.lo mmap.lo mprotect.lo mremap.lo munmap.lo poll.lo restore.lo sigaction.lo sigaltstack.lo signal.lo fflush.lo __stdio_exit.lo ofl.lo stderr.lo memcpy.lo memset.lo memmove.lo __lock.lo __syscall_cp.lo __set_thread_area.lo default_attr.lo read.lo write.lo block.lo raise.lo abort.lo abort_lock.lo"

(
  cd "$stage_dir/members"
  # shellcheck disable=SC2086
  "$LLVM_AR_BIN" x "$stage_dir/libc.a" $musl_members
)

mkdir -p build
set --
for c in $crt_objs; do
  set -- "$@" "$stage_dir/crt/$c"
done
for m in $musl_members; do
  set -- "$@" "$stage_dir/members/$m"
done

rm -f "build/.libmusl_rust_runtime.a.$$"
"$LLVM_AR_BIN" rcsD "build/.libmusl_rust_runtime.a.$$" "$@"
mv -f "build/.libmusl_rust_runtime.a.$$" build/libmusl_rust_runtime.a
