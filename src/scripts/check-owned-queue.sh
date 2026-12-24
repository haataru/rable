#!/usr/bin/env bash
# Native and independently compiled C observations of a private owned queue.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="${1:-target/debug/rable}"
test -x "$driver"
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]]
for tool in cc nm readelf timeout; do command -v "$tool" >/dev/null; done
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
source=examples/owned-queue/main.rb
"$driver" build-scalar-object "$source" --entry exercise -o "$tmp/queue.o"
header="$(readelf -W -h "$tmp/queue.o")"
grep -Eq '^  Class:[[:space:]]+ELF64$' <<< "$header"
grep -Eq '^  Type:[[:space:]]+REL \(Relocatable file\)$' <<< "$header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' <<< "$header"
symbols="$(nm --format=posix -g --defined-only "$tmp/queue.o")"
awk 'NF { if ($1 != "rable_entry_scalar" || $2 != "T") bad=1; ++n }
     END { if (bad || n != 1) exit 1 }' <<< "$symbols"
test -z "$(nm --format=posix --undefined-only "$tmp/queue.o")"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/owned-queue/hosted.c "$tmp/queue.o" -o "$tmp/hosted"
timeout 5s "$tmp/hosted"
echo "Owned queue state: independent C scalar transport passed."

for source in examples/owned-queue/{main,field_index_order,empty_field}.rb; do
    "$driver" verify "$source"
    "$driver" validate "$source"
done
for source in examples/owned-queue/invalid_{head,len}.rb examples/owned-queue/negative/*.rb; do
    if "$driver" verify "$source"; then
        printf 'unexpected verification success: %s\n' "$source" >&2
        exit 1
    fi
done
