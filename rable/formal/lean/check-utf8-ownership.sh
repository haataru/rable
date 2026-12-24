#!/usr/bin/env bash
# Independent finite UTF-8 grammar and abstract owner transitions.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
lean_bin="${LEAN:-lean}"
rable_bin="${RABLE:-$root/target/debug/rable}"

cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0 (see lean-toolchain)." >&2
    exit 1
fi
if ! lean_output="$("$lean_bin" -DwarningAsError=true Utf8OwnerModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.Utf8OwnerModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 33) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only UTF-8 ownership check: 33 theorems."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi
# The separate native suites supply concrete observations, not the proof of
# this specification or the converse theorem for the compiler.
cd "$root"
rable_bin="$(realpath "$rable_bin")"
bash tests/integration/check-owned-utf8-source.sh "$rable_bin"
bash tests/integration/check-owned-string-source.sh "$rable_bin"
observation="$("$rable_bin" validate examples/owned-string/main.rb 2>&1)"
printf '%s\n' "$observation"
grep -Fq 'full return 0x000000000000002a' <<< "$observation"
grep -Fq 'full return 0x0000000000000014' <<< "$observation"
grep -Fq 'Native exit byte 42 agrees with a decoded ELF policy' <<< "$observation"
echo "Independent UTF-8 check passed: 33 Lean theorems and both source/native suites."
