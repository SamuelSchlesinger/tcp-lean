#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically compile the core single-threaded `-fno-exceptions -fno-rtti` LLVM 22.1.8
# libc++ runtime translation units (`string.cpp`, `stdexcept.cpp`, `exception.cpp`, `memory.cpp`,
# `new_helpers.cpp`) into `build/liblibcxx_runtime.a`.

set -eu
export LC_ALL=C

CLANGXX="${CLANGXX:-$HOME/.local/opt/llvm-22.1.8/bin/clang++}"
AR="${AR:-$HOME/.local/opt/llvm-22.1.8/bin/llvm-ar}"
SYSROOT="${AARCH64_MUSL_SYSROOT:-$HOME/.local/opt/aarch64-musl-sysroot-22.1.8}"

if [ ! -x "$CLANGXX" ]; then
  echo "error: missing LLVM clang++ at $CLANGXX (run scripts/ci/install-toolchain.sh llvm-cc)" >&2
  exit 1
fi
if [ ! -x "$AR" ]; then
  echo "error: missing llvm-ar at $AR (run scripts/ci/install-toolchain.sh llvm-cc)" >&2
  exit 1
fi
if [ ! -d "$SYSROOT/src/libcxx" ]; then
  echo "error: missing libc++ sources at $SYSROOT/src/libcxx (run scripts/ci/install-toolchain.sh llvm-sysroot)" >&2
  exit 1
fi

# Inherit deterministic base codegen flags from `rust-obj2lean`'s `CFLAGS`, with an identical
# standalone fallback.
base_cflags="${CFLAGS:--target aarch64-linux-musl -mcpu=generic -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident}"

mkdir -p build
stage_dir="$(TMPDIR="${TMPDIR:-$PWD/build}" mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

# Note: `libcxxabi` public headers (`cxxabi.h`, `__cxxabi_config.h`) are already staged under
# `$SYSROOT/include/c++/v1`; `$SYSROOT/src/libcxx` provides internal `include/*.h` and
# `support/runtime/*.ipp` headers. `-Wno-#warnings` quiets the expected upstream `#warning` stubs
# in `support/runtime/exception_fallback.ipp` and `exception_pointer_unimplemented.ipp` under
# `-fno-exceptions`.
tus="string.cpp stdexcept.cpp exception.cpp memory.cpp new_helpers.cpp"

objs=""
for tu in $tus; do
  src="$SYSROOT/src/libcxx/$tu"
  if [ ! -f "$src" ]; then
    echo "error: missing libc++ translation unit $src" >&2
    exit 1
  fi
  obj="$stage_dir/${tu%.cpp}.o"
  # shellcheck disable=SC2086
  "$CLANGXX" $base_cflags \
    -std=c++20 \
    -fno-exceptions \
    -fno-rtti \
    -fno-threadsafe-statics \
    -fno-c++-static-destructors \
    -fno-aligned-allocation \
    -Wno-#warnings \
    --sysroot="$SYSROOT" \
    -isystem "$SYSROOT/include/c++/v1" \
    -I"$SYSROOT/src/libcxx" \
    -D_LIBCPP_BUILDING_LIBRARY \
    -D_LIBCPP_HAS_NO_EXCEPTIONS \
    -D_LIBCPP_HAS_NO_THREADS \
    -D_LIBCPP_DISABLE_AVAILABILITY \
    -D_LIBCPP_DISABLE_VISIBILITY_ANNOTATIONS \
    -DNDEBUG \
    -ffile-prefix-map="$SYSROOT=/sysroot" \
    -c "$src" \
    -o "$obj"
  objs="$objs $obj"
done

rm -f "build/.liblibcxx_runtime.a.$$"
# shellcheck disable=SC2086
"$AR" rcsD "build/.liblibcxx_runtime.a.$$" $objs
mv -f "build/.liblibcxx_runtime.a.$$" build/liblibcxx_runtime.a
