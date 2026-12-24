#!/usr/bin/env bash
# Concrete native/model and independent C observation of private bounded record journal.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="${1:-target/debug/rable}"
test -x "$driver"
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]]
for tool in cc nm readelf timeout; do command -v "$tool" >/dev/null; done
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
source=examples/range-buffer-codec/journal_main.rb
"$driver" build-scalar-object "$source" --entry exercise -o "$tmp/table.o"
header="$(readelf -W -h "$tmp/table.o")"
grep -Eq '^  Class:[[:space:]]+ELF64$' <<< "$header"
grep -Eq '^  Type:[[:space:]]+REL \(Relocatable file\)$' <<< "$header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' <<< "$header"
symbols="$(nm --format=posix -g --defined-only "$tmp/table.o")"
awk 'NF { if ($1 != "rable_entry_scalar" || $2 != "T") bad=1; ++n }
     END { if (bad || n != 1) exit 1 }' <<< "$symbols"
test -z "$(nm --format=posix --undefined-only "$tmp/table.o")"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/range-buffer-codec/journal_hosted.c "$tmp/table.o" -o "$tmp/hosted"
timeout 5s "$tmp/hosted"
echo "Bounded record journal: independent C scalar transport passed."

for source in examples/range-buffer-codec/{journal_main,journal_wide,journal_generation_limit}.rb; do
    "$driver" verify "$source"
    "$driver" validate "$source"
done
for source in examples/range-buffer-codec/journal_invalid_*.rb; do
    if "$driver" verify "$source"; then
        printf 'unexpected verification success: %s\n' "$source" >&2
        exit 1
    fi
done
