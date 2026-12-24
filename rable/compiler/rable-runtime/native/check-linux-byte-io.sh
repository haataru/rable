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
rustc "${flags[@]}" "$here/linux-byte-io.rs" -o "$tmp/runtime.o"
[[ -z $(nm -u "$tmp/runtime.o") ]]
exports=$(nm -g --defined-only "$tmp/runtime.o" | awk '{print $NF}' | sort)
[[ $exports == $'rable_io_read_byte\nrable_io_write_byte' ]]
rustc "${flags[@]}" "$here/linux-byte-io-test.rs" -o "$tmp/test.o"
as --64 -o "$tmp/start.o" "$here/linux-buffer-test-start.S"
ld -static -z noexecstack --build-id=none -o "$tmp/run" "$tmp/start.o" "$tmp/test.o" "$tmp/runtime.o"
if readelf -l "$tmp/run" | grep -q INTERP; then
    echo 'unexpected dynamic interpreter' >&2
    exit 1
fi

# Check arbitrary bytes, including NUL and 0xff, with both a pipe and a file.
printf '\000\377' > "$tmp/multiple"
printf '\000' > "$tmp/expect"
"$tmp/run" < "$tmp/multiple" > "$tmp/out"
cmp "$tmp/out" "$tmp/expect"
printf '\377' > "$tmp/expect"
printf '\377' | "$tmp/run" > "$tmp/out"
cmp "$tmp/out" "$tmp/expect"
printf 'Q' | "$tmp/run" | cmp - <(printf 'Q')

# Each status has a distinct ordinary return. Closed descriptors produce
# failure rather than an arbitrary fd lookup or an implicit retry.
status=0
"$tmp/run" < /dev/null > "$tmp/out" || status=$?
[[ $status == 21 && ! -s "$tmp/out" ]]
status=0
"$tmp/run" 0<&- > "$tmp/out" || status=$?
[[ $status == 22 && ! -s "$tmp/out" ]]
status=0
printf 'Q' | "$tmp/run" 1>&- || status=$?
[[ $status == 23 ]]
status=0
printf 'Q' | "$tmp/run" > /dev/full || status=$?
[[ $status == 23 ]]

# Reuse the fixed startup with a distinct harness entry. No user source
# or arguments are interpolated into assembler or commands.
sed 's/call test_buffer/call test_invalid_byte/' "$here/linux-buffer-test-start.S" > "$tmp/start-invalid.S"
as --64 -o "$tmp/start-invalid.o" "$tmp/start-invalid.S"
ld -static -z noexecstack --build-id=none -o "$tmp/invalid" "$tmp/start-invalid.o" "$tmp/test.o" "$tmp/runtime.o"
"$tmp/invalid" > "$tmp/out"
[[ ! -s "$tmp/out" ]]
echo 'native byte I/O: exact data, EOF, errors, closed descriptors, invalid bytes passed'
