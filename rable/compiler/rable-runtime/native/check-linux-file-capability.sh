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
rustc "${flags[@]}" --cfg rable_buffer_file "$here/linux-buffer.rs" -o "$tmp/file.o"
rustc "${flags[@]}" --cfg rable_buffer_file --cfg rable_buffer_stream --cfg rable_buffer_bulk --cfg rable_buffer_utf8 "$here/linux-buffer.rs" -o "$tmp/all.o"
for object in base file all; do
    [[ -z $(nm -u "$tmp/$object.o") ]]
done
base_exports=$'rable_buffer_cap\nrable_buffer_grow\nrable_buffer_len\nrable_buffer_new\nrable_buffer_push\nrable_buffer_read\nrable_buffer_release\nrable_buffer_write'
[[ $(nm -g --defined-only "$tmp/base.o" | awk '{print $NF}' | sort) == "$base_exports" ]]
file_exports=$(printf '%s\n%s\n%s\n%s\n' "$base_exports" rable_file_open_readonly rable_file_read_into rable_file_close | sort)
[[ $(nm -g --defined-only "$tmp/file.o" | awk '{print $NF}' | sort) == "$file_exports" ]]
all_exports=$(printf '%s\n%s\n%s\n%s\n%s\n%s\n' "$file_exports" rable_buffer_read_stdin rable_buffer_write_stdout rable_buffer_append_from rable_buffer_reserve_additional rable_buffer_utf8_valid | sort)
[[ $(nm -g --defined-only "$tmp/all.o" | awk '{print $NF}' | sort) == "$all_exports" ]]

# Explicitly exercise the raw syscall-reply classifier, including impossible
# results which a trusted kernel will never produce in a native fixture.
rustc --edition 2024 --target x86_64-unknown-linux-gnu --test -D warnings --cfg rable_buffer_file "$here/linux-buffer.rs" -o "$tmp/status-test"
"$tmp/status-test"

names=(normal fd_denied read_error)
as --64 -o "$tmp/start.o" "$here/linux-buffer-test-start.S"
for i in "${!names[@]}"; do
    name=${names[$i]}
    cc -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -fno-stack-protector -fno-pie -DCASE="$((i+1))" -c "$here/linux-file-capability-test.c" -o "$tmp/test.o"
    ld -static -z noexecstack --build-id=none -o "$tmp/$name" "$tmp/start.o" "$tmp/test.o" "$tmp/file.o"
    if readelf -l "$tmp/$name" | grep -q INTERP; then
        echo 'unexpected dynamic interpreter' >&2
        exit 1
    fi
done
python3 "$here/file-capability-observe.py" "$tmp"
