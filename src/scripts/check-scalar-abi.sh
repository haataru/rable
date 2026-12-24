#!/usr/bin/env bash
# Independent hosted C ABI observations. No kernel boot or external pointers.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="${1:-target/debug/rable}"
test -x "$driver"
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]]
for tool in cc nm readelf timeout; do
    command -v "$tool" >/dev/null
done
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

source=examples/scalar-abi/transport.rb
harness=examples/scalar-abi/hosted.c

check_metadata() {
    local object="$1" header symbols
    header="$(readelf -W -h "$object")"
    grep -Eq '^  Class:[[:space:]]+ELF64$' <<< "$header"
    grep -Eq '^  Type:[[:space:]]+REL \(Relocatable file\)$' <<< "$header"
    grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' <<< "$header"
    symbols="$(nm --format=posix -g --defined-only "$object")"
    awk 'NF { if ($1 != "rable_entry_scalar" || $2 != "T") bad=1; ++n }
         END { if (bad || n != 1) exit 1 }' <<< "$symbols"
    test -z "$(nm --format=posix --undefined-only "$object")"
    if readelf -W -S "$object" | grep -Eq '[[:space:]]\.(interp|dynamic)[[:space:]]'; then
        echo "Unexpected dynamic metadata in scalar object." >&2
        return 1
    fi
}

check_case() {
    local entry="$1" macro="$2" mode="${3:-build-scalar-object}"
    local object="$tmp/$mode-$entry.o" executable="$tmp/$mode-$entry"
    "$driver" "$mode" "$source" --entry "$entry" -o "$object"
    check_metadata "$object"
    cc -std=c11 -Wall -Wextra -Werror -O2 -no-pie -Wl,-z,noexecstack \
        "-D$macro" "$harness" "$object" -o "$executable"
    timeout 5s "$executable"
    printf 'Independent C scalar transport passed: %s (%s)\n' "$entry" "$mode"
}

for width in 8 16 32 64; do
    check_case "signed$width" "SIGNED$width"
    check_case "unsigned$width" "UNSIGNED$width"
done
check_case invert INVERT
check_case empty_result EMPTY_RESULT
check_case constant CONSTANT
check_case eight EIGHT
check_case increment INCREMENT

# Certify a small source module separately to avoid claiming that the whole
# transport exercise's SMT obligations all lie in the independent fragment.
cat > "$tmp/linear.rb" <<'RABLE'
#[verified] #[total]
fn increment(x: u64) -> u64
    ensures { x == 18446744073709551615 || result == x + 1 }
    ensures { x != 18446744073709551615 || result == x }
{
    if x == 18446744073709551615 { return x; }
    return x + 1;
}
RABLE
source="$tmp/linear.rb"
check_case increment INCREMENT build-linear-scalar-object
source=examples/scalar-abi/transport.rb

# Same source and entry produce a deterministic object.
"$driver" build-scalar-object "$source" --entry eight -o "$tmp/repeat.o"
cmp "$tmp/build-scalar-object-eight.o" "$tmp/repeat.o"
printf 'preserve\n' > "$tmp/existing.o"
if "$driver" build-scalar-object "$source" --entry eight -o "$tmp/existing.o"; then
    echo "Unexpected overwrite of existing object." >&2
    exit 1
fi
printf 'preserve\n' > "$tmp/expected"
cmp "$tmp/existing.o" "$tmp/expected"

for source in examples/scalar-abi/negative/*.rb; do
    [[ "$source" != */nonlinear_linear_mode.rb ]] || continue
    if "$driver" build-scalar-object "$source" --entry entry -o "$tmp/denied.o"; then
        echo "Unexpected scalar admission: $source" >&2
        exit 1
    fi
    test ! -e "$tmp/denied.o"
done
source=examples/scalar-abi/negative/nonlinear_linear_mode.rb
"$driver" build-scalar-object "$source" --entry entry -o "$tmp/ordinary.o"
if "$driver" build-linear-scalar-object "$source" --entry entry -o "$tmp/denied.o"; then
    echo "Unexpected nonlinear independent certification." >&2
    exit 1
fi
test ! -e "$tmp/denied.o"
echo "Scalar object metadata, full-width C observations and admission checks passed."
