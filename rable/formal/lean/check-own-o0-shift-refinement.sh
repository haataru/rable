#!/usr/bin/env bash
# Independent Lean-only checked u8 left-shift local refinement.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_bin="${LEAN:-lean}"
cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0 (see lean-toolchain)." >&2
    exit 1
fi
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
"$lean_bin" -DwarningAsError=true -o "$work/FixedBitwiseModel.olean" FixedBitwiseModel.lean >/dev/null
if ! lean_output="$(LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true OwnO0ShiftRefinement.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.OwnO0ShiftRefinement\.[A-Za-z0-9_]+. / { bad=1; next }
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
echo "Own O0 checked u8 left-shift local refinement: 14 theorems checked."
