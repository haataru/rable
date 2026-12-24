#!/usr/bin/env bash
set -euo pipefail

[[ $(uname -s) = Linux && $(uname -m) = x86_64 ]] || {
    echo 'requires Linux x86-64' >&2
    exit 1
}
here=$(cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# No libc, no language-level pointer interface, no dynamic loader.
flags=(-std=c11 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -fno-stack-protector -fno-pie)
rustc --edition 2024 --crate-type lib --emit=obj -C opt-level=2 -C panic=abort -C relocation-model=static -D warnings "$here/linux-buffer.rs" -o "$tmp/runtime.o"
[[ -z $(nm -u "$tmp/runtime.o") ]]
as --64 -o "$tmp/start.o" "$here/linux-buffer-test-start.S"

for mode in regular denied; do
    extra=()
    if [[ $mode == denied ]]; then
        extra=(-DTEST_ALLOCATION_DENIAL)
    fi
    cc "${flags[@]}" "${extra[@]}" -c "$here/linux-buffer-test.c" -o "$tmp/test.o"
    ld -static -o "$tmp/$mode" "$tmp/start.o" "$tmp/test.o" "$tmp/runtime.o"
    if readelf -l "$tmp/$mode" | grep -q INTERP; then
        echo 'unexpected dynamic interpreter' >&2
        exit 1
    fi
done

"$tmp/regular"
prlimit --as=524288:524288 -- "$tmp/denied"
echo 'native byte-buffer ABI: regular and real allocation-denial traces passed'
