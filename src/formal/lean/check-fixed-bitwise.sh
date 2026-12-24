#!/usr/bin/env bash
# Independent fixed-width bitwise model, then actual Rable fixtures.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../rable" && pwd)"
lean_bin="${LEAN:-lean}"
rable_bin="${RABLE:-$root/target/debug/rable}"

cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0 (see lean-toolchain)." >&2
    exit 1
fi
if ! lean_output="$("$lean_bin" -DwarningAsError=true FixedBitwiseModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.FixedBitwiseModel\.[A-Za-z0-9_]+. / { bad=1; next }
    seen[$0]++ { bad=1; next }
    /depends on axioms:/ {
        sub(/^.*depends on axioms: \[/, "")
        sub(/\]$/, "")
        n=split($0, items, /, */)
        for (i=1; i<=n; ++i)
            if (items[i]!="propext" && items[i]!="Classical.choice" && items[i]!="Quot.sound") bad=1
        ++count
        next
    }
    /does not depend on any axioms$/ { ++count; next }
    { bad=1 }
    END { if (bad || count != 36) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only bitwise cross-check: 36 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/fixed-bitwise
positive() {
    local file="$base/$1.rb" expected="$2" bits="$3" output
    "$rable_bin" verify "$file"
    if ! output="$("$rable_bin" validate "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        return 1
    fi
    printf '%s\n' "$output"
    grep -Fxq "MIR and native exit agree: $expected" <<< "$output"
    grep -Fq "MIR and decoded ELF model agree on full return (exit $expected," <<< "$output"
    grep -Fq "bits $bits)" <<< "$output"
}
negative() {
    local file="$base/$1.rb" output
    shift
    if output="$("$rable_bin" verify "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected verification success: $file" >&2
        return 1
    fi
    printf '%s\n' "$output"
    for pattern in "$@"; do grep -Eqi "$pattern" <<< "$output"; done
}
positive i8 255 0xffffffffffffffff
positive u8 254 0x00000000000000fe
positive i16 255 0xffffffffffffffff
positive u16 1 0x0000000000000001
positive i32 0 0xffffffff80000000
positive u32 0 0x0000000000000000
positive i64 0 0x8000000000000000
positive u64 255 0xffffffffffffffff
positive metadata 5 0x0000000000000305
positive lazy_math 1 0x0000000000000001
positive operand_order 5 0x0000000000000005
negative width_count 'refuted' 'shift' 'i=8'
negative huge_count 'refuted' 'shift' 'i=18446744073709551615'
negative negative_count 'MIR|refuted' 'shift|count|u64|negative|range|overflow'
negative wrong_count_type 'MIR' 'type|expected|u64|count'
negative mixed_types 'MIR' 'type|expected|integer|width'
negative bool_operand 'MIR' 'type|integer|bool|bitwise'
negative math_operand_range 'refuted' 'ensures|defined|range' 'x=255'
negative false_post 'refuted' 'ensures' 'x=1'
negative ordinary_add 'refuted' 'overflow' 'x=255'

# Bitvector obligations are not independently certified by a linear
# arithmetic certificate. A symbolic, valid XOR proof must not silently
# be represented as a successful linear-only admission.
if output="$("$rable_bin" certify-linear "$base/u32.rb" 2>&1)"; then
    printf '%s\n' "$output" >&2
    echo "Unexpected linear-only certification of a bitvector obligation." >&2
    exit 1
fi
printf '%s\n' "$output"
grep -Eqi 'unsupported|bit|linear' <<< "$output"
echo "Independent bitwise check passed: 36 Lean theorems, eleven full-width native validations, nine rejections and rejected linear-only certification."
