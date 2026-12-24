#!/usr/bin/env bash
# Independent generic sum model and concrete Rable specializations.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true GenericSumModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.GenericSumModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 39) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only generic sum cross-check: 39 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/generic-sums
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

positive option_result 42
positive api/main 42
positive audit_full_width 255 0xffffffffffffffff
positive audit_modules/main 42
positive audit_lazy_guard 42
negative nominal_mismatch 'type|nominal|mismatch'
negative wrong_accessor 'expected enum.*found'
negative nonexhaustive 'exhaustive|missing'
negative false_payload 'refuted' 'ensures' 'counterexample'
negative wrong_arity 'arity|argument'
negative invalid_unused 'missing|unknown|unsupported|scalar'
negative audit_undefined_guard 'refuted' 'definedness' 'counterexample: x=Err, x.Err.0=false'
negative audit_unused_match 'same nominal enum specialization'
negative audit_bound_name 'bound scalar type parameter'
echo "Independent generic sum check passed: 39 Lean theorems, five validated fixtures and nine rejections."
