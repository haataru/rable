#!/usr/bin/env bash
# Full-width native/model and independent C bitfield observations.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="${1:-target/debug/rable}"
test -x "$driver"
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]]
for tool in cc nm readelf timeout; do command -v "$tool" >/dev/null; done
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
source=examples/bitwise/page_flags/main.rb
"$driver" build-scalar-object "$source" --entry exercise -o "$tmp/flags.o"
header="$(readelf -W -h "$tmp/flags.o")"
grep -Eq '^  Class:[[:space:]]+ELF64$' <<< "$header"
grep -Eq '^  Type:[[:space:]]+REL \(Relocatable file\)$' <<< "$header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' <<< "$header"
symbols="$(nm --format=posix -g --defined-only "$tmp/flags.o")"
awk 'NF { if ($1 != "rable_entry_scalar" || $2 != "T") bad=1; ++n }
     END { if (bad || n != 1) exit 1 }' <<< "$symbols"
test -z "$(nm --format=posix --undefined-only "$tmp/flags.o")"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/bitwise/page_flags/hosted.c "$tmp/flags.o" -o "$tmp/hosted"
timeout 5s "$tmp/hosted"
echo "Independent C metadata word transport: all 256 canonical words and invalid cases passed."

for source in examples/bitwise/page_flags/main.rb examples/bitwise/signed*.rb examples/bitwise/unsigned*.rb examples/bitwise/precedence_snapshot.rb; do
    "$driver" verify "$source"
    "$driver" validate "$source"
done
for source in examples/bitwise/negative/*.rb; do
    if "$driver" verify "$source"; then
        printf 'unexpected verification success: %s\n' "$source" >&2
        exit 1
    fi
done
"$driver" build-scalar-object examples/bitwise/linear_unsupported.rb --entry entry -o "$tmp/ordinary.o"
if "$driver" build-linear-scalar-object examples/bitwise/linear_unsupported.rb --entry entry -o "$tmp/denied.o"; then
    echo "Unexpected independent linear admission of a bitvector obligation." >&2
    exit 1
fi
test ! -e "$tmp/denied.o"
