#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically compile the three minimal static AArch64 ET_EXEC ELF64 binaries
# used by `ProofLib/Testing/Effects/`:
# - `cat_c.elf`    (C, alternating 64-byte `read`/`write` `cat`, stack buffer)
# - `cat_rs.elf`   (Rust, alternating 64-byte `read`/`write` `cat`, static `.bss` buffer)
# - `ct_upper.elf` (C, branchless constant-time ASCII uppercase)
#
# Pass `--check` to verify byte-for-byte reproducibility against committed ELFs.

set -euo pipefail

check=0
if [[ "${1:-}" == "--check" ]]; then
  check=1
  shift
fi
if [[ $# -ne 0 ]]; then
  echo "Usage: $0 [--check]" >&2
  exit 2
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
STAGE="$DIR/.build_stage"
rm -rf "$STAGE"
mkdir -p "$STAGE"
trap 'rm -rf "$STAGE"' EXIT

ZIG_CFLAGS=(
  -target aarch64-linux-musl
  -O2
  -g0
  -nostdlib
  -static
  -fno-pie
  -fno-stack-protector
  -fno-asynchronous-unwind-tables
  -fno-unwind-tables
  -Wl,--build-id=none
  -no-pie
  -Wl,-z,max-page-size=4096
)

# 1. C cat (stack buffer, alternating 64-byte read/write)
zig cc "${ZIG_CFLAGS[@]}" -o "$STAGE/cat_c.elf" "$DIR/cat_c.c"

# 2. Rust cat (static .bss buffer, alternating 64-byte read/write; compile with rustc, link statically with zig cc)
rustc +1.98.1 \
  --target aarch64-unknown-linux-musl \
  --edition 2021 \
  --crate-type bin \
  --emit=obj \
  -C opt-level=2 \
  -C panic=abort \
  -C relocation-model=static \
  -C force-unwind-tables=no \
  -o "$STAGE/cat_rs.o" \
  "$DIR/cat_rs.rs"

zig cc "${ZIG_CFLAGS[@]}" -o "$STAGE/cat_rs.elf" "$STAGE/cat_rs.o"

# 3. C branchless constant-time ASCII uppercase
zig cc "${ZIG_CFLAGS[@]}" -fno-vectorize -fno-slp-vectorize -o "$STAGE/ct_upper.elf" "$DIR/ct_upper.c"

for name in cat_c.elf cat_rs.elf ct_upper.elf; do
  if [[ "$check" == 1 ]]; then
    cmp -s "$DIR/$name" "$STAGE/$name" || {
      echo "error: $DIR/$name differs from freshly built binary" >&2
      exit 1
    }
    echo "OK: $name reproducible ($(sha256sum "$DIR/$name" | awk '{print $1}'))"
  else
    cp "$STAGE/$name" "$DIR/$name"
    chmod 0755 "$DIR/$name"
    echo "BUILT: $name ($(wc -c < "$DIR/$name") bytes, sha256 $(sha256sum "$DIR/$name" | awk '{print $1}'))"
  fi
done
