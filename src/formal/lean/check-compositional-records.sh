#!/usr/bin/env bash
# Independent compositional record model, then actual Rable fixtures.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true CompositionalRecordModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.CompositionalRecordModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 30) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only compositional-record cross-check: 30 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/compositional-records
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
positive module/main 53
positive source_order 29
positive wide_return 8
negative nominal_mismatch 'MIR|module' 'type|expected|nominal|record'
negative cycle_self 'MIR|module' 'cycle|recursive|recursion'
negative cycle_mutual 'MIR|module' 'cycle|recursive|recursion'
negative missing_field 'MIR' 'missing|field'
negative duplicate_field 'MIR' 'duplicate|field'
negative owned_reference 'MIR' 'record|reference|field|layout'
negative overwidth_record_array 'MIR' 'record|array|field|layout'
negative owned_sum 'MIR' 'record|enum|sum|field|layout'
negative word_cap 'MIR' 'word|layout|32|limit'
negative abi_cap 'MIR' 'ABI|word|32|limit'
negative depth_cap 'MIR' 'depth|nest|limit'
negative false_post 'refuted' 'ensures' 'p.child.x=1'

# The existing closed freestanding ABI can observe the same nested-record
# computation via a chosen root entry, without exposing record transport.
if [[ "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
    echo "Full compositional record check requires Linux x86-64." >&2
    exit 1
fi
tmp="$(mktemp -d)"
trap 'rm -f -- "$tmp/boot.o" "$tmp/boot.elf"; rmdir -- "$tmp"' EXIT
"$rable_bin" build-object "$base/module/main.rb" --entry object_entry -o "$tmp/boot.o"
header="$(readelf -h "$tmp/boot.o")"
grep -Eq 'Class:[[:space:]]+ELF64' <<< "$header"
grep -Eq 'Type:[[:space:]]+REL' <<< "$header"
grep -Eq 'Machine:[[:space:]]+Advanced Micro Devices X86-64' <<< "$header"
exports="$(nm -g --defined-only --format=posix "$tmp/boot.o")"
printf '%s\n' "$exports" | awk 'NF != 0 { if ($1 != "rable_entry" || $2 != "T") bad=1; ++n } END { if (bad || n != 1) exit 1 }'
[[ -z "$(nm -u "$tmp/boot.o")" ]]
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -fno-pie -no-pie \
  "$base/closed_host.c" "$tmp/boot.o" -o "$tmp/boot.elf"
"$tmp/boot.elf"
echo "Independent compositional-record check passed: 30 Lean theorems, three native validations, one hosted closed-entry object and twelve rejections."
