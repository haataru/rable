#!/usr/bin/env bash
# Independent structured loop control and real native fixtures.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true StructuredLoopControlModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.StructuredLoopControlModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 35) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only structured loop control cross-check: 35 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/structured-loop-control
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

positive actual_break 42
positive while_continue 42
positive range_loan 42
positive nested_match 42
positive upper_early 254 0xfffffffffffffffe
negative negative/outside_break 'break requires an enclosing executable loop'
negative negative/outside_continue 'continue requires an enclosing executable loop'
negative negative/labelled_break 'expected `;`'
negative negative/dead_suffix 'unreachable statement'
negative negative/no_progress 'unknown' 'decreases' 'SAT witness did not reproduce the required MIR failure within replay limits'
negative negative/invariant_continue 'unknown' 'invariant.*preservation' 'unvalidated inductive countermodel'
negative negative/break_false_guard 'refuted' 'ensures'
negative negative/break_false_invariant 'refuted' 'ensures'
negative negative/outer_loan_retained 'live exclusive loan'
negative negative/escaped_loan 'lexical loan'
negative negative/return_contract 'refuted' 'ensures'
echo "Independent structured loop control check passed: 35 Lean theorems, five validated fixtures and eleven rejections."
