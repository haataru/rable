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
rustc "${flags[@]}" "$here/linux-buffer.rs" -o "$tmp/base.o"
rustc "${flags[@]}" --cfg rable_buffer_bulk "$here/linux-buffer.rs" -o "$tmp/bulk.o"
[[ -z $(nm -u "$tmp/base.o") && -z $(nm -u "$tmp/bulk.o") ]]
base_exports=$'rable_buffer_cap\nrable_buffer_grow\nrable_buffer_len\nrable_buffer_new\nrable_buffer_push\nrable_buffer_read\nrable_buffer_release\nrable_buffer_write'
[[ $(nm -g --defined-only "$tmp/base.o" | awk '{print $NF}' | sort) == "$base_exports" ]]
bulk_exports=$(printf '%s\n%s\n%s\n' "$base_exports" rable_buffer_append_from rable_buffer_reserve_additional | sort)
[[ $(nm -g --defined-only "$tmp/bulk.o" | awk '{print $NF}' | sort) == "$bulk_exports" ]]
as --64 -o "$tmp/start.o" "$here/linux-buffer-test-start.S"
for mode in regular denied; do
    extra=()
    if [[ $mode == denied ]]; then extra=(-DTEST_ALLOCATION_DENIAL); fi
    cc -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -fno-stack-protector -fno-pie "${extra[@]}" -c "$here/linux-buffer-bulk-test.c" -o "$tmp/test.o"
    ld -static -z noexecstack --build-id=none -o "$tmp/$mode" "$tmp/start.o" "$tmp/test.o" "$tmp/bulk.o"
    if readelf -l "$tmp/$mode" | grep -q INTERP; then
        echo 'unexpected dynamic interpreter' >&2
        exit 1
    fi
done
"$tmp/regular"
prlimit --as=524288:524288 -- "$tmp/denied"
echo 'native bulk buffer: reserve, append, exact bytes and real allocation denial passed'
