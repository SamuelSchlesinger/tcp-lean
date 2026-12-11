#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically stage the stock Zig 0.16.0 musl 1.2.5 + compiler_rt AArch64 runtime objects
# (`crt1.o`, startup/TLS/syscall/exit `libc.a` members, and `memset`/`memcpy` from `libcompiler_rt.a`)
# into `build/libmusl_runtime.a` using the exact `snapshot-link --stock` staging recipe.

set -eu
export LC_ALL=C

ZIG_BIN="${ZIG:-zig}"
RUSTC_BIN="${RUSTC:-rustc}"
OBJCOPY_BIN="${OBJCOPY:-llvm-objcopy}"
LLVM_AR_BIN="${LLVM_AR:-llvm-ar}"

if ! command -v "$OBJCOPY_BIN" >/dev/null 2>&1 || ! command -v "$LLVM_AR_BIN" >/dev/null 2>&1; then
  if "$RUSTC_BIN" +1.98.1 --version >/dev/null 2>&1; then
    SYSROOT="$("$RUSTC_BIN" +1.98.1 --print sysroot)"
    HOST_TRIPLE="$("$RUSTC_BIN" +1.98.1 -vV | sed -n 's/^host: //p')"
  elif command -v "$RUSTC_BIN" >/dev/null 2>&1; then
    SYSROOT="$("$RUSTC_BIN" --print sysroot)"
    HOST_TRIPLE="$("$RUSTC_BIN" -vV | sed -n 's/^host: //p')"
  else
    SYSROOT=""
    HOST_TRIPLE=""
  fi
  if [ -n "$SYSROOT" ] && [ -n "$HOST_TRIPLE" ]; then
    RUST_LLVM_BIN="$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin"
    if ! command -v "$OBJCOPY_BIN" >/dev/null 2>&1 && [ -x "$RUST_LLVM_BIN/llvm-objcopy" ]; then
      OBJCOPY_BIN="$RUST_LLVM_BIN/llvm-objcopy"
    fi
    if ! command -v "$LLVM_AR_BIN" >/dev/null 2>&1 && [ -x "$RUST_LLVM_BIN/llvm-ar" ]; then
      LLVM_AR_BIN="$RUST_LLVM_BIN/llvm-ar"
    fi
  fi
fi

stage_dir="$(mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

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
libc_src=""
crt_rt_src=""
for tok in $lld_line; do
  case "$tok" in
    */crt1.o) crt1_src="$tok" ;;
    */libc.a) libc_src="$tok" ;;
    */libcompiler_rt.a) crt_rt_src="$tok" ;;
  esac
done

if [ -z "$crt1_src" ] || [ -z "$libc_src" ] || [ -z "$crt_rt_src" ]; then
  echo "error: missing crt1.o, libc.a, or libcompiler_rt.a in zig cc -v link line" >&2
  exit 1
fi

"$OBJCOPY_BIN" --strip-debug "$crt1_src" "$stage_dir/crt1.o"
"$OBJCOPY_BIN" --enable-deterministic-archives --strip-debug "$libc_src" "$stage_dir/libc.a"
"$OBJCOPY_BIN" --enable-deterministic-archives --strip-debug "$crt_rt_src" "$stage_dir/libcompiler_rt.a"

mkdir -p "$stage_dir/members"
musl_members="__libc_start_main.o __init_tls.o exit.o _Exit.o __set_thread_area.o read.o write.o __syscall_cp.o syscall_ret.o __errno_location.o default_attr.o __environ.o defsysinfo.o libc.o"

(
  cd "$stage_dir/members"
  # shellcheck disable=SC2086
  "$LLVM_AR_BIN" x "$stage_dir/libc.a" $musl_members
)

mkdir -p "$stage_dir/rt"
(
  cd "$stage_dir/rt"
  "$LLVM_AR_BIN" x "$stage_dir/libcompiler_rt.a" libcompiler_rt_zcu.o
)
"$OBJCOPY_BIN" \
  --only-section=.text.compiler_rt.memset \
  --only-section=.rela.text.compiler_rt.memset \
  --only-section=.text.compiler_rt.memcpy.memcpyFast \
  --only-section=.rela.text.compiler_rt.memcpy.memcpyFast \
  --only-section=.symtab \
  --only-section=.strtab \
  --only-section=.shstrtab \
  --strip-unneeded \
  "$stage_dir/rt/libcompiler_rt_zcu.o" \
  "$stage_dir/compiler_rt_memops.o"

mkdir -p build
set -- "$stage_dir/crt1.o"
for m in $musl_members; do
  set -- "$@" "$stage_dir/members/$m"
done
set -- "$@" "$stage_dir/compiler_rt_memops.o"

rm -f "build/.libmusl_runtime.a.$$"
"$LLVM_AR_BIN" rcsD "build/.libmusl_runtime.a.$$" "$@"
mv -f "build/.libmusl_runtime.a.$$" build/libmusl_runtime.a
