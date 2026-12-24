#!/usr/bin/env bash
# Independent whole-owner copyback model and actual source observations.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true ExclusiveOwnedProcedureModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.ExclusiveOwnedProcedureModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 17) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only exclusive owned procedure check: 17 theorems."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=examples/exclusive-owned-procedures
positive() {
    local file="$base/$1.rb" expected="$2" output
    "$rable_bin" verify "$file"
    output="$("$rable_bin" validate "$file" 2>&1)"
    printf '%s\n' "$output"
    grep -Fxq "MIR and native exit agree: $expected" <<< "$output"
    grep -Fq "MIR and decoded ELF model agree on full return (exit $expected," <<< "$output"
}
negative() {
    local file="$base/$1.rb" output path
    shift
    if output="$("$rable_bin" verify "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected verification success: $file" >&2
        return 1
    fi
    printf '%s\n' "$output"
    for pattern in "$@"; do grep -Eqi "$pattern" <<< "$output"; done
    path="$tempdir/denied"
    if "$rable_bin" build "$file" -o "$path" > /dev/null 2>&1; then
        echo "Unexpected build success: $file" >&2
        return 1
    fi
    [[ ! -e "$path" ]]
}
tempdir="$(mktemp -d)"
trap 'rm -rf -- "$tempdir"' EXIT
positive main 42
positive order_and_precondition 42
negative false_frame 'refuted:' 'ensures' 'counterexample'
negative false_precondition 'refuted:' 'requires|precondition'
negative aliased_actual 'MIR:' 'reservation'
echo "Independent whole-owner check passed: 17 Lean theorems, two native validations and three rejections."
