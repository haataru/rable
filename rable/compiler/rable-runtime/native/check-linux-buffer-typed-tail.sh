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
base_exports=$'rable_buffer_cap\nrable_buffer_grow\nrable_buffer_len\nrable_buffer_new\nrable_buffer_push\nrable_buffer_read\nrable_buffer_release\nrable_buffer_write'
with_exports() {
    printf '%s\n' "$base_exports" "$@" | sort
}
check_object() {
    local name=$1 expected=$2 actual
    shift 2
    rustc "${flags[@]}" "$@" "$here/linux-buffer.rs" -o "$tmp/$name.o"
    [[ -z $(nm -u "$tmp/$name.o") ]]
    # Exactly defined global TEXT symbols, no accidental data, helper,
    # libc, or additional runtime import/export surface.
    actual=$(nm -g --defined-only "$tmp/$name.o" | awk 'NF != 3 || $2 != "T" { exit 1 } { print $NF }' | sort)
    [[ $actual == "$expected" ]]
    readelf -h "$tmp/$name.o" | grep -q 'Type:.*REL (Relocatable file)'
    readelf -h "$tmp/$name.o" | grep -q 'Machine:.*X86-64'
    if readelf -SW "$tmp/$name.o" | grep -E '[[:space:]]\.(interp|dynamic|dynsym|dynstr)[[:space:]]' >/dev/null; then
        echo "unexpected dynamic section in $name" >&2
        exit 1
    fi
}

# The admitted base, independent existing options, and existing mixed
# options continue to have exactly their old export sets. Only the private
# typed-tail configuration contains the ninth symbol.
check_object base "$base_exports"
check_object typed-tail "$(with_exports rable_buffer_truncate_tail)" --cfg rable_buffer_typed_tail
check_object bulk "$(with_exports rable_buffer_append_from rable_buffer_reserve_additional)" --cfg rable_buffer_bulk
check_object utf8 "$(with_exports rable_buffer_utf8_valid)" --cfg rable_buffer_utf8
check_object path "$(with_exports rable_file_path_valid)" --cfg rable_buffer_path_valid
check_object utf8-path "$(with_exports rable_buffer_utf8_valid rable_file_path_valid)" --cfg rable_buffer_utf8 --cfg rable_buffer_path_valid
check_object stream "$(with_exports rable_buffer_read_stdin rable_buffer_write_stdout)" --cfg rable_buffer_stream
check_object file "$(with_exports rable_file_open_readonly rable_file_read_into rable_file_close)" --cfg rable_buffer_file
check_object all "$(with_exports rable_buffer_append_from rable_buffer_reserve_additional rable_buffer_utf8_valid rable_buffer_read_stdin rable_buffer_write_stdout rable_file_open_readonly rable_file_read_into rable_file_close)" --cfg rable_buffer_file --cfg rable_buffer_stream --cfg rable_buffer_bulk --cfg rable_buffer_utf8

for other in rable_buffer_bulk rable_buffer_utf8 rable_buffer_stream rable_buffer_file rable_buffer_path_valid; do
    if rustc "${flags[@]}" --cfg rable_buffer_typed_tail --cfg "$other" "$here/linux-buffer.rs" -o "$tmp/mixed.o" >"$tmp/mixed.log" 2>&1; then
        echo "unexpected typed-tail ABI combination: $other" >&2
        exit 1
    fi
    grep -q 'typed-tail runtime must be isolated from other optional buffer ABI profiles' "$tmp/mixed.log"
done

# Rust unit harness over test-owned arrays only: no runtime mmap, unmap,
# kernel read/write, allocation-denial simulation, or generated ELF execution.
rustc --edition 2024 --target x86_64-unknown-linux-gnu --test -D warnings --cfg rable_buffer_typed_tail "$here/linux-buffer.rs" -o "$tmp/pure-tail-tests"
"$tmp/pure-tail-tests" --test-threads=1

echo 'typed-tail: exact isolated exports and pure bounded tail transactions passed'
