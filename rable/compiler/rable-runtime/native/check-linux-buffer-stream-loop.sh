#!/usr/bin/env bash
set -euo pipefail

[[ $(uname -s) = Linux && $(uname -m) = x86_64 ]] || {
    echo 'requires Linux x86-64' >&2
    exit 1
}
here=$(cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

flags=(--edition 2024 --target x86_64-unknown-linux-gnu --crate-type lib --emit=obj -C opt-level=2 -C panic=abort -C relocation-model=static -D warnings)
rustc "${flags[@]}" --cfg rable_buffer_stream "$here/linux-buffer.rs" -o "$tmp/stream.o"
rustc "${flags[@]}" "$here/linux-byte-io.rs" -o "$tmp/io.o"
[[ -z $(nm -u "$tmp/stream.o") && -z $(nm -u "$tmp/io.o") ]]
as --64 -o "$tmp/start.o" "$here/linux-buffer-test-start.S"
for chunked in 0 1; do
    cc -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -fno-stack-protector -fno-pie -DCHUNKED="$chunked" -c "$here/linux-buffer-stream-loop-test.c" -o "$tmp/loop.o"
    ld -static -z noexecstack --build-id=none -o "$tmp/loop-$chunked" "$tmp/start.o" "$tmp/loop.o" "$tmp/stream.o" "$tmp/io.o"
    if readelf -l "$tmp/loop-$chunked" | grep -q INTERP; then
        echo 'unexpected dynamic interpreter' >&2
        exit 1
    fi
done
python3 "$here/bulk-stream-loop-observe.py" "$tmp/loop-0" "$tmp/loop-1"
