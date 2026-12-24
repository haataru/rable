#!/usr/bin/env bash
# Independent exclusive-reference state-effect model. Full compiler fixture
# checks require integrated phase18; the Lean-only check is standalone.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true ExclusiveReferenceModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.ExclusiveReferenceModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 25) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only exclusive-reference cross-check: 25 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build integrated phase18 Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/exclusive-ref-effects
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
positive direct_write 16
positive disjoint_swap 72
positive nested_forward 8
positive loop_effect 3
positive snapshot_scalar 29
positive snapshot_array 29
negative alias_rejected 'MIR' 'alias|borrow|exclusive'
negative weak_postcondition 'refuted|unknown' 'ensures'
negative stale_loop 'refuted|unknown' 'invariant'
negative reserved_read 'MIR' 'alias|borrow|exclusive|reserved|access|loan'
negative reserved_mutation 'MIR' 'alias|borrow|exclusive|reserved|access|loan'
negative shared_reserved_mutation 'MIR' 'alias|borrow|exclusive|reserved|access|loan'
echo "Independent exclusive-reference check passed: 25 Lean theorems, six validated cases and six rejections."
