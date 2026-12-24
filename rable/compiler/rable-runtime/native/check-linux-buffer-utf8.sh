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
rustc "${flags[@]}" --cfg rable_buffer_utf8 "$here/linux-buffer.rs" -o "$tmp/utf8.o"
rustc "${flags[@]}" --cfg rable_buffer_path_valid "$here/linux-buffer.rs" -o "$tmp/path.o"
rustc "${flags[@]}" --cfg rable_buffer_utf8 --cfg rable_buffer_path_valid "$here/linux-buffer.rs" -o "$tmp/utf8-path.o"
for object in base utf8 path utf8-path; do
    [[ -z $(nm -u "$tmp/$object.o") ]]
done
base_exports=$'rable_buffer_cap\nrable_buffer_grow\nrable_buffer_len\nrable_buffer_new\nrable_buffer_push\nrable_buffer_read\nrable_buffer_release\nrable_buffer_write'
[[ $(nm -g --defined-only "$tmp/base.o" | awk '{print $NF}' | sort) == "$base_exports" ]]
utf8_exports=$(printf '%s\n%s\n' "$base_exports" rable_buffer_utf8_valid | sort)
[[ $(nm -g --defined-only "$tmp/utf8.o" | awk '{print $NF}' | sort) == "$utf8_exports" ]]
path_exports=$(printf '%s\n%s\n' "$base_exports" rable_file_path_valid | sort)
utf8_path_exports=$(printf '%s\n%s\n' "$utf8_exports" rable_file_path_valid | sort)
[[ $(nm -g --defined-only "$tmp/path.o" | awk '{print $NF}' | sort) == "$path_exports" ]]
[[ $(nm -g --defined-only "$tmp/utf8-path.o" | awk '{print $NF}' | sort) == "$utf8_path_exports" ]]

# Embed independent expected outcomes in a read-only test section.
python3 "$here/utf8-corpus.py" > "$tmp/corpus.bin"
cat > "$tmp/corpus.S" <<'ASM'
.section .rodata,"a",@progbits
.globl corpus_bytes
.type corpus_bytes,@object
corpus_bytes:
.incbin "corpus.bin"
corpus_end:
.size corpus_bytes, corpus_end-corpus_bytes
.p2align 3
.globl corpus_size
.type corpus_size,@object
corpus_size:
.quad corpus_end-corpus_bytes
.size corpus_size, 8
.section .note.GNU-stack,"",@progbits
ASM
(cd "$tmp"; as --64 -o corpus.o corpus.S)
as --64 -o "$tmp/start.o" "$here/linux-buffer-test-start.S"
cc -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -fno-stack-protector -fno-pie -c "$here/linux-buffer-utf8-test.c" -o "$tmp/test.o"
ld -static -z noexecstack --build-id=none -o "$tmp/run" "$tmp/start.o" "$tmp/test.o" "$tmp/utf8.o" "$tmp/corpus.o"
if readelf -l "$tmp/run" | grep -q INTERP; then
    echo 'unexpected dynamic interpreter' >&2
    exit 1
fi
"$tmp/run"
echo 'native initialized-prefix UTF-8: independent strict decoder and edge cases agree'

# Test the independent path-only configuration against the same oracle.
cc -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -fno-stack-protector -fno-pie -c "$here/linux-buffer-path-valid-test.c" -o "$tmp/path-test.o"
ld -static -z noexecstack --build-id=none -o "$tmp/path-run" "$tmp/start.o" "$tmp/path-test.o" "$tmp/path.o" "$tmp/corpus.o"
if readelf -l "$tmp/path-run" | grep -q INTERP; then
    echo 'unexpected dynamic interpreter' >&2
    exit 1
fi
"$tmp/path-run"
echo 'native pure path validity: independent Unicode corpus and initialized pathname boundaries agree'