#!/usr/bin/env bash
# Independent closed-entry model and ordinary scalar ABI object fixtures.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true ScalarAbiModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.ScalarAbiModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 27) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only scalar ABI cross-check: 27 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build integrated scalar ABI Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

export LC_ALL=C
cd "$root"
base=../src/formal/lean/fixtures/scalar-abi
cc_bin="${CC:-cc}"
if [[ "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
    echo "Full scalar ABI check requires native Linux x86-64." >&2
    exit 1
fi
# Fail explicitly when the planned CLI is absent; the Lean-only mode is
# independently available before the feature's compiler integration.
help_output="$("$rable_bin" --help 2>&1)"
if ! grep -Fq 'build-scalar-object' <<< "$help_output"; then
    echo "Scalar ABI compiler command not implemented in this binary; use --lean-only." >&2
    exit 1
fi
tmp="$(mktemp -d)"
trap 'rm -f -- "$tmp/"*.o "$tmp/"*.elf; rmdir -- "$tmp"' EXIT

positive() {
    local entry="$1" test_case="$2" object="$tmp/$1.o" exe="$tmp/$1.elf" header exports imports
    "$rable_bin" build-scalar-object "$base/entries.rb" --entry "$entry" -o "$object"
    header="$(readelf -h "$object")"
    grep -Eq 'Class:[[:space:]]+ELF64' <<< "$header"
    grep -Eq 'Type:[[:space:]]+REL' <<< "$header"
    grep -Eq 'Machine:[[:space:]]+Advanced Micro Devices X86-64' <<< "$header"
    exports="$(nm -g --defined-only --format=posix "$object")"
    printf '%s\n' "$exports" | awk 'NF != 0 { if ($1 != "rable_entry_scalar" || $2 != "T") bad=1; ++n } END { if (bad || n != 1) exit 1 }'
    imports="$(nm -u "$object")"
    [[ -z "$imports" ]]
    "$cc_bin" -std=c11 -O2 -Wall -Wextra -Werror -fno-pie -no-pie \
        -DABI_CASE="$test_case" "$base/harness.c" "$object" -o "$exe"
    "$exe"
    echo "Hosted C scalar ABI checked: $entry"
}
reject_object() {
    local file="$1" entry="$2" object="$tmp/rejected.o" output
    if output="$("$rable_bin" build-scalar-object "$file" --entry "$entry" -o "$object" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected object publication: $file ($entry)" >&2
        return 1
    fi
    printf '%s\n' "$output"
    [[ ! -e "$object" ]]
}
"$rable_bin" verify "$base/entries.rb"
positive echo_i8 1
positive echo_i16 2
positive echo_i32 3
positive echo_i64 4
positive echo_u8 5
positive echo_u16 6
positive echo_u32 7
positive echo_u64 8
positive echo_bool 9
positive eight_words 10
positive unit_value 11
positive zero_words 12

# Distinguish invalid external entry selection from proof rejection.
for entry in conditional nonliteral_true reference array_arg array_result nine_args generic unverified nontotal; do
    "$rable_bin" verify "$base/$entry.rb"
    reject_object "$base/$entry.rb" selected
done
reject_object "$base/entries.rb" missing_entry
if output="$("$rable_bin" verify "$base/false_post.rb" 2>&1)"; then
    printf '%s\n' "$output" >&2
    echo "Unexpected admission of false postcondition." >&2
    exit 1
fi
printf '%s\n' "$output"
grep -qi 'refuted' <<< "$output"
grep -qi 'ensures' <<< "$output"
reject_object "$base/false_post.rb" selected
echo "Independent scalar ABI check passed: 27 Lean theorems, twelve hosted C/ELF cases and eleven rejected object requests."
