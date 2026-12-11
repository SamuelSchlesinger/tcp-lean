#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
rm -rf target/verified-obj
RUSTFLAGS="-C force-unwind-tables=no -C jump-tables=no" cargo rustc --release --no-default-features --target aarch64-unknown-linux-musl --target-dir target/verified-obj -- --emit=obj
cp target/verified-obj/aarch64-unknown-linux-musl/release/deps/tcprs-*.o build/tcprs.o
