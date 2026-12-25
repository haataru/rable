#!/usr/bin/env bash
# Independent bounded normalized const generic record model and native fixtures.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
lean_bin="${LEAN:-lean}"
rable_bin="${RABLE:-$root/target/debug/rable}"

cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0 (see lean-toolchain)." >&2
    exit 1
fi
if ! lean_output="$("$lean_bin" -DwarningAsError=true ConstGenericRecordModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.ConstGenericRecordModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    echo "Lean-only const generic record cross-check: 36 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=formal/lean/fixtures/const-generic-records
positive() {
    local file="$base/$1.rb" expected="$2" output
    "$rable_bin" verify "$file"
    if ! output="$("$rable_bin" validate "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        return 1
    fi
    printf '%s\n' "$output"
    grep -Fxq "MIR and native exit agree: $expected" <<< "$output"
    grep -Fq "MIR and decoded ELF model agree on full return (exit $expected," <<< "$output"
    if [[ -n "${3:-}" ]]; then grep -Fq "bits $3" <<< "$output"; fi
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

positive queue/main 42
positive owned_response 0 0x8000000000000000
positive zero_phantom 42
positive abi_boundary 42
positive nested_const_template 42 0x000000000000002a
negative negative/phantom_mismatch 'expected Record'
negative negative/zero_type_mismatch 'expected Record'
negative negative/phantom_cap 'const generic capacity exceeds 32'
negative negative/layout_cap 'record layout exceeds 32 flattened scalar words'
negative negative/abi_cap 'exceeds 32 flattened ABI words'
negative negative/empty_root 'record layout requires at least one stored scalar word'
negative negative/unknown "unknown symbol 'Missing'"
negative negative/signed 'exact u64'
negative negative/wrong_marker "symbol 'N' has the wrong declaration kind"
negative negative/unused_invalid_leaf 'owned record leaf'
negative negative/recursive_nested_const_template 'recursive nested const-generic'
negative negative/nested_const_capacity 'capacity exceeds 32'
negative negative/bounds 'refuted' 'bounds'
negative negative/false_frame 'refuted' 'ensures' 'counterexample'
echo "Independent const generic record check passed: 36 Lean theorems, five validated fixtures and fourteen rejections."
