#!/usr/bin/env bash
# Independent finite-state lemmas paired with actual compiler/model fixtures.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../rable" && pwd)"
lean_bin="${LEAN:-lean}"
rable_bin="${RABLE:-$root/target/debug/rable}"
cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.19.0,"* ]]
if ! lean_output="$("$lean_bin" -DwarningAsError=true EnumModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
# All propositions are checked by Lean; omega can use the standard classical
# axiom basis, but custom axioms, sorryAx, extra diagnostics and missing reports fail.
printf '%s\n' "$lean_output" | awk '
    /^.RableEnumModel\.[A-Za-z0-9_]+. depends on axioms:/ {
      sub(/^.*depends on axioms: \[/, ""); sub(/\]$/, "");
      n=split($0, items, /, */);
      for (i=1;i<=n;++i) if (items[i]!="propext" && items[i]!="Classical.choice" && items[i]!="Quot.sound") exit 1;
      ++count; next
    }
    /^.RableEnumModel\.[A-Za-z0-9_]+. does not depend on any axioms$/ {++count; next}
    {exit 1}
    END {if(count!=13) exit 1}
'
if [[ "${1:-}" == "--lean-only" ]]; then echo "13 enum theorems checked."; exit 0; fi
cd "$root"
check_valid() {
    local file="../src/formal/lean/fixtures/enums/$1.rb" exit="$2" output
    "$rable_bin" verify "$file"
    output="$("$rable_bin" validate "$file" 2>&1)"
    printf '%s\n' "$output"
    grep -Fxq "MIR and native exit agree: $exit" <<< "$output"
    grep -Fq "MIR and decoded ELF model agree on full return (exit $exit," <<< "$output"
}
check_invalid() {
    local file="../src/formal/lean/fixtures/enums/negative/$1.rb" kind="$2" output
    if output="$("$rable_bin" verify "$file" 2>&1)"; then
        echo "Unexpected verification success: $file" >&2; return 1
    fi
    printf '%s\n' "$output"
    grep -Fq 'refuted:' <<< "$output"
    grep -Fq "$kind check" <<< "$output"
}
check_valid transitions 42
check_valid singleton 1
if output="$("$rable_bin" verify ../src/formal/lean/fixtures/enums/negative/false_transition.rb 2>&1)"; then
    echo 'Unexpected transition contract admission' >&2; exit 1
fi
printf '%s\n' "$output"
grep -Fq 'refuted:' <<< "$output"
grep -Eq 's=(Idle|Ready)' <<< "$output"
if output="$("$rable_bin" verify ../src/formal/lean/fixtures/enums/negative/missing_arm.rb 2>&1)"; then
    echo 'Unexpected incomplete match admission' >&2; exit 1
fi
printf '%s\n' "$output"
grep -Ei 'exhaust|missing' <<< "$output"
echo 'Independent finite-state comparison passed: thirteen Lean theorems, two native programs, two rejected cases.'
