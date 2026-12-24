#!/usr/bin/env bash
# Independent parametric product lemmas paired with actual compiler/model fixtures.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../rable" && pwd)"
lean_bin="${LEAN:-lean}"
rable_bin="${RABLE:-$root/target/debug/rable}"
cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.19.0,"* ]]
if ! lean_output="$("$lean_bin" -DwarningAsError=true GenericRecordModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
# All propositions are checked by Lean; omega can use the standard classical
# axiom basis, but custom axioms, sorryAx, extra diagnostics and missing reports fail.
printf '%s\n' "$lean_output" | awk '
    /^.RableGenericModel\.[A-Za-z0-9_]+. depends on axioms:/ {
      sub(/^.*depends on axioms: \[/, ""); sub(/\]$/, "");
      n=split($0, items, /, */);
      for (i=1;i<=n;++i) if (items[i]!="propext" && items[i]!="Classical.choice" && items[i]!="Quot.sound") exit 1;
      ++count; next
    }
    /^.RableGenericModel\.[A-Za-z0-9_]+. does not depend on any axioms$/ {++count; next}
    {exit 1}
    END {if(count!=12) exit 1}
'
if [[ "${1:-}" == "--lean-only" ]]; then echo "12 generic record theorems checked."; exit 0; fi
cd "$root"
check_valid() {
    local file="../src/formal/lean/fixtures/generic-records/$1.rb" exit="$2" output
    "$rable_bin" verify "$file"
    output="$("$rable_bin" validate "$file" 2>&1)"
    printf '%s\n' "$output"
    grep -Fxq "MIR and native exit agree: $exit" <<< "$output"
    grep -Fq "MIR and decoded ELF model agree on full return (exit $exit," <<< "$output"
}
check_invalid() {
    local file="../src/formal/lean/fixtures/generic-records/negative/$1.rb" kind="$2" output
    if output="$("$rable_bin" verify "$file" 2>&1)"; then
        echo "Unexpected verification success: $file" >&2; return 1
    fi
    printf '%s\n' "$output"
    grep -Fq 'refuted:' <<< "$output"
    grep -Fq "$kind check" <<< "$output"
}
check_valid pair_swap 249
check_valid box 127
check_valid owned_nested_values 42
if output="$("$rable_bin" verify ../src/formal/lean/fixtures/generic-records/negative/false_box.rb 2>&1)"; then
    echo 'Unexpected box contract admission' >&2; exit 1
fi
printf '%s\n' "$output"
grep -Fq 'refuted:' <<< "$output"
grep -Fq 'b.value=7' <<< "$output"
if output="$("$rable_bin" verify ../src/formal/lean/fixtures/generic-records/negative/phantom_mismatch.rb 2>&1)"; then
    echo 'Unexpected nominal instance coercion' >&2; exit 1
fi
printf '%s\n' "$output"
grep -Ei 'expected|mismatch' <<< "$output"
echo 'Independent generic record comparison passed: twelve Lean theorems, three native programs, two rejected cases.'
