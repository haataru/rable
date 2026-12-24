#!/usr/bin/env bash
# Independent Lean finite-value theorems + matching Rable return fixtures.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true ReturnedAggregateModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.ReturnedAggregateModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 22) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only aggregate cross-check: 22 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/aggregate-results
positive() {
    local file="$base/$1.rb" expected="$2" output
    echo "Rable expects admission and matching aggregate-return observation: $file -> $expected"
    "$rable_bin" verify "$file"
    if ! output="$("$rable_bin" validate "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        return 1
    fi
    printf '%s\n' "$output"
    grep -Fxq "MIR and native exit agree: $expected" <<< "$output"
    grep -Fq "MIR and decoded ELF model agree on full return (exit $expected," <<< "$output"
}
negative() {
    local file="$base/$1.rb" output
    shift
    echo "Rable expects a refuted aggregate postcondition: $file"
    if output="$("$rable_bin" verify "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected verification success" >&2
        return 1
    fi
    printf '%s\n' "$output"
    grep -qi 'refuted' <<< "$output"
    grep -qi 'ensures' <<< "$output"
    for pattern in "$@"; do grep -Fqi "$pattern" <<< "$output"; done
}
positive direct_index 5
positive copy_array 14
positive empty_array 0
positive record_copy 17
positive direct_record 6
positive wide_abi 78
negative bad_array_post 'x=1'
negative bad_record_post
echo "Independent aggregate-return cross-check passed: 22 Lean theorems, six validated and two refuted Rable cases."
