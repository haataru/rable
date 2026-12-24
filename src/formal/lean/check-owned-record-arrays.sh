#!/usr/bin/env bash
# Independent owned array-field and bounded queue model, then actual Rable fixtures.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true OwnedRecordArrayModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.OwnedRecordArrayModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 31) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only owned array-field cross-check: 31 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/owned-record-arrays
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
positive module/main 110
positive nested_field 79
positive rhs_index_order 30
positive empty_field 0
positive whole_array 42
negative relative_bounds 'refuted' 'bounds' 'i=2'
negative signed_bounds 'refuted' 'bounds' 'i=-1'
negative zero_index 'refuted|MIR' 'bounds|index'
negative wrong_extent 'MIR' 'array|extent|length|type|expected'
negative wrong_element 'MIR' 'type|expected|element'
negative zero_record 'MIR' 'zero|empty|word|layout'
negative cap 'MIR' 'word|layout|32|limit'
negative nested_array 'MIR' 'array|field|layout'
negative overwidth_record_array 'MIR' 'array|record|field|layout'
negative immutable 'MIR' 'mutable|immutable'
negative loaned 'MIR' 'loan|reference|borrow|record'
negative stale_old 'refuted' 'ensures' 'input.inner.data\[1\]=30'

# The existing checked scalar ABI observes the entire queue artifact from a
# normal hosted caller; the source entry has no external array or pointer.
if [[ "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
    echo "Full owned array-field check requires Linux x86-64." >&2
    exit 1
fi
tmp="$(mktemp -d)"
trap 'rm -f -- "$tmp/queue.o" "$tmp/queue.elf"; rmdir -- "$tmp"' EXIT
"$rable_bin" build-scalar-object "$base/module/main.rb" --entry observed_queue -o "$tmp/queue.o"
header="$(readelf -h "$tmp/queue.o")"
grep -Eq 'Class:[[:space:]]+ELF64' <<< "$header"
grep -Eq 'Type:[[:space:]]+REL' <<< "$header"
grep -Eq 'Machine:[[:space:]]+Advanced Micro Devices X86-64' <<< "$header"
exports="$(nm -g --defined-only --format=posix "$tmp/queue.o")"
printf '%s\n' "$exports" | awk 'NF != 0 { if ($1 != "rable_entry_scalar" || $2 != "T") bad=1; ++n } END { if (bad || n != 1) exit 1 }'
[[ -z "$(nm -u "$tmp/queue.o")" ]]
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -fno-pie -no-pie \
  "$base/scalar_host.c" "$tmp/queue.o" -o "$tmp/queue.elf"
"$tmp/queue.elf"
echo "Independent owned array-field check passed: 31 Lean theorems, five native validations, one hosted scalar-entry object and twelve rejections."
