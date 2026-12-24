#!/usr/bin/env bash
# Independent Lean theorem checks plus paired Rable verification cases.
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

# Warnings (including unproved declarations) fail. Each theorem's reported
# axiom list is independently restricted to Lean's documented standard basis.
if ! lean_output="$("$lean_bin" -DwarningAsError=true RableModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    /depends on axioms:/ {
        sub(/^.*depends on axioms: \[/, "")
        sub(/\]$/, "")
        n=split($0, items, /, */)
        for (i=1; i<=n; ++i)
            if (items[i]!="propext" && items[i]!="Classical.choice" && items[i]!="Quot.sound") exit 1
        ++count
        next
    }
    /does not depend on any axioms/ { ++count; next }
    { exit 1 }
    END { if (count != 33) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only cross-check: 33 declarations checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi
cd "$root"
check_good() {
    local file="$1" expected="$2" output
    echo "Rable expects admission and matching MIR/ELF observation: $file -> $expected"
    "$rable_bin" verify "$file"
    if ! output="$("$rable_bin" validate "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        return 1
    fi
    printf '%s\n' "$output"
    grep -Fxq "MIR and native exit agree: $expected" <<< "$output"
    grep -Fq "MIR and decoded ELF model agree on full return (exit $expected," <<< "$output"
}
check_bad() {
    local file="$1" pattern="$2" output
    echo "Rable expects a refuted obligation: $file"
    if output="$("$rable_bin" verify "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected verification success." >&2
        return 1
    fi
    printf '%s\n' "$output"
    grep -qi 'refuted' <<< "$output"
    grep -qi "$pattern" <<< "$output"
}
check_good ../src/formal/lean/fixtures/assignment.rb 9
check_good examples/bounded_at.rb 7
check_good examples/verified_calls.rb 42
check_good examples/binary_search.rb 3
check_good examples/countdown.rb 0
check_bad ../src/formal/lean/fixtures/signed_overflow.rb Overflow
check_bad ../src/formal/lean/fixtures/unsigned_overflow.rb Overflow
check_bad examples/negative/off_by_one.rb 'x=1'
check_bad examples/negative/out_of_bounds.rb Bounds
echo "Independent theorem and fixture cross-check passed."
