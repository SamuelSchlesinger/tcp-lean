#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically stage `frc_cli.o` together with the non-overlapping hybrid C static runtime
# objects linked into `snapshot-link --stock` Formal-RFC C CLIs:
#   1. `frc_cli.o` compiled from `frc_cli.c` via `zig cc 0.16.0` (`aarch64-linux-musl`).
#   2. 13 Zig 0.16.0 CRT/stdio/global `.o` members (`crt1.o`, `__libc_start_main.o`, `__init_tls.o`,
#      `exit.o`, `_Exit.o`, `__set_thread_area.o`, `read.o`, `write.o`, `__syscall_cp.o`,
#      `default_attr.o`, `__environ.o`, `defsysinfo.o`, `libc.o`).
#   3. 10 Rust 1.98.1 `self-contained/libc.a` allocator-dependency `.lo` members
#      (`__errno_location.lo`, `__lock.lo`, `memcpy.lo`, `memset.lo`, `memmove.lo`, `mmap.lo`,
#      `mprotect.lo`, `mremap.lo`, `munmap.lo`, `syscall_ret.lo`), keeping exact `.o`/`.lo`
#      archive member filenames so `AtomId`s match `Musl` and `MuslRust` definitionally while
#      remaining disjoint from `VerifiedLibraries/Mallocng`.

set -eu
export LC_ALL=C

ZIG_BIN="${ZIG:-zig}"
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

stage_dir="$(mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

"$ZIG_BIN" cc -target aarch64-linux-musl -O2 -fno-sanitize=all -fno-pie -no-pie -static \
  -ffunction-sections -fdata-sections -g0 -I. -c frc_cli.c -o "$stage_dir/frc_cli.o"

for src in frc_subcmds frc_cmd_helpers frc_handles frc_utf8; do
  "$ZIG_BIN" cc -target aarch64-linux-musl -O2 -fno-sanitize=all -fno-pie -no-pie -static \
    -ffunction-sections -fdata-sections -fno-jump-tables -fno-builtin-strlen -fno-builtin-memchr \
    -Wall -Wextra -Werror -g0 -I. \
    -c "${src}.c" -o "$stage_dir/${src}.o"
done

cat > "$stage_dir/probe.c" <<'EOF'
int main(void) { return 0; }
EOF

"$ZIG_BIN" cc -target aarch64-linux-musl -O2 -fno-sanitize=all -fno-pie -no-pie -static \
  -g0 -c "$stage_dir/probe.c" -o "$stage_dir/probe.o"

link_log="$("$ZIG_BIN" cc -target aarch64-linux-musl -O2 -fno-sanitize=all -fno-pie -no-pie -static \
  -v "$stage_dir/probe.o" -o "$stage_dir/probe" 2>&1)"

lld_line="$(printf '%s\n' "$link_log" | grep 'ld\.lld' | grep "$stage_dir/probe.o" | head -n 1)"
if [ -z "$lld_line" ]; then
  echo "error: failed to locate ld.lld invocation in zig cc -v output" >&2
  exit 1
fi

crt1_src=""
zig_libc_src=""
for tok in $lld_line; do
  case "$tok" in
    */crt1.o) crt1_src="$tok" ;;
    */libc.a) zig_libc_src="$tok" ;;
  esac
done

if [ -z "$crt1_src" ] || [ -z "$zig_libc_src" ]; then
  echo "error: missing crt1.o or libc.a in zig cc -v link line" >&2
  exit 1
fi

"$OBJCOPY_BIN" --strip-debug "$crt1_src" "$stage_dir/crt1.o"
"$OBJCOPY_BIN" --enable-deterministic-archives --strip-debug "$zig_libc_src" "$stage_dir/zig_libc.a"

mkdir -p "$stage_dir/zig_members"
zig_musl_members="__libc_start_main.o __init_tls.o exit.o _Exit.o __set_thread_area.o read.o write.o __syscall_cp.o default_attr.o __environ.o defsysinfo.o libc.o"

(
  cd "$stage_dir/zig_members"
  # shellcheck disable=SC2086
  "$LLVM_AR_BIN" x "$stage_dir/zig_libc.a" $zig_musl_members
)

cp "$SELF_CONTAINED/libc.a" "$stage_dir/rust_libc.a"
chmod u+w "$stage_dir/rust_libc.a"
mkdir -p "$stage_dir/vmlock_work" "$stage_dir/rust_members"
(
  cd "$stage_dir/vmlock_work"
  "$LLVM_AR_BIN" x "$stage_dir/rust_libc.a" vmlock.lo
  "$OBJCOPY_BIN" --redefine-sym __vm_wait=__vmlock_unused_vm_wait "$stage_dir/vmlock_work/vmlock.lo"
  "$LLVM_AR_BIN" rcsD "$stage_dir/rust_libc.a" "$stage_dir/vmlock_work/vmlock.lo"
)

rust_musl_members="__errno_location.lo __lock.lo memcpy.lo memset.lo memmove.lo mmap.lo mprotect.lo mremap.lo munmap.lo syscall_ret.lo"

(
  cd "$stage_dir/rust_members"
  # shellcheck disable=SC2086
  "$LLVM_AR_BIN" x "$stage_dir/rust_libc.a" $rust_musl_members
)

mkdir -p build
set -- "$stage_dir/frc_cli.o" "$stage_dir/crt1.o"
for m in $zig_musl_members; do
  set -- "$@" "$stage_dir/zig_members/$m"
done
for m in $rust_musl_members; do
  set -- "$@" "$stage_dir/rust_members/$m"
done
for src in frc_subcmds frc_cmd_helpers frc_handles frc_utf8; do
  set -- "$@" "$stage_dir/${src}.o"
done

rm -f "build/.libfrc_cli_runtime.a.$$"
"$LLVM_AR_BIN" rcsD "build/.libfrc_cli_runtime.a.$$" "$@"
mv -f "build/.libfrc_cli_runtime.a.$$" build/libfrc_cli_runtime.a
