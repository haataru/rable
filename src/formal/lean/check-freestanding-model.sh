#!/usr/bin/env bash
# Independent closed-entry model and ordinary freestanding object fixtures.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true FreestandingModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.FreestandingModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 14) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only freestanding cross-check: 14 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

export LC_ALL=C
cd "$root"
base=../src/formal/lean/fixtures/freestanding
tmp="$(mktemp -d)"
trap 'rm -f -- "$tmp/"*.o; rmdir -- "$tmp"' EXIT

positive() {
    local file="$base/$1.rb" object="$tmp/$1.o" header exports imports
    "$rable_bin" verify "$file"
    "$rable_bin" build-object "$file" --entry boot_main -o "$object"
    header="$(readelf -h "$object")"
    printf '%s\n' "$header" | grep -Eq 'Class:[[:space:]]+ELF64'
    printf '%s\n' "$header" | grep -Eq 'Type:[[:space:]]+REL'
    printf '%s\n' "$header" | grep -Eq 'Machine:[[:space:]]+Advanced Micro Devices X86-64'
    exports="$(nm -g --defined-only --format=posix "$object")"
    printf '%s\n' "$exports" | awk 'NF != 0 { if ($1 != "rable_entry" || $2 != "T") bad=1; ++n } END { if (bad || n != 1) exit 1 }'
    imports="$(nm -u "$object")"
    [[ -z "$imports" ]]
    echo "Object checked: $file -> ELF64 ET_REL x86-64, sole export rable_entry, no unresolved imports."
}

reject_object() {
    local file="$1" entry="$2" object="$tmp/rejected.o" output
    if output="$("$rable_bin" build-object "$file" --entry "$entry" -o "$object" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected object publication: $file" >&2
        return 1
    fi
    printf '%s\n' "$output"
    [[ ! -e "$object" ]]
}

positive closed_entry
positive bool_entry
positive unit_entry

# Each of these fixtures is a valid verified module but cannot be exposed
# at the designated closed freestanding boundary.
for name in parameterized aggregate_entry conditional_entry unverified_entry nontotal_entry; do
    file="$base/$name.rb"
    "$rable_bin" verify "$file"
    reject_object "$file" boot_main
done
reject_object "$base/closed_entry.rb" missing_entry

# Unlike gate failures, the false postcondition must fail ordinary verification.
if output="$("$rable_bin" verify "$base/bad_post.rb" 2>&1)"; then
    printf '%s\n' "$output" >&2
    echo "Unexpected verification success for false postcondition." >&2
    exit 1
fi
printf '%s\n' "$output"
grep -qi 'refuted' <<< "$output"
grep -qi 'ensures' <<< "$output"
reject_object "$base/bad_post.rb" boot_main

echo "Independent freestanding check passed: 14 Lean theorems, three relocatable objects, seven rejected object requests."
echo "This script does not execute or boot any object."
