#!/usr/bin/env bash
# Independent general bounded power-of-two map arithmetic and region frame; no target artifact.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_bin="${LEAN:-lean}"
cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.19.0,"* ]] || { echo 'Expected Lean 4.19.0.' >&2; exit 1; }
if ! lean_output="$("$lean_bin" -DwarningAsError=true DynamicMapPowerTwo.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.DynamicMapPowerTwo\.[A-Za-z0-9_]+. / { bad=1; next }
    seen[$1]++ { bad=1; next }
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
    echo 'Unexpected Lean axiom or missing theorem report.' >&2
    exit 1
fi
echo 'Independent bounded map power-two arithmetic: 31 checked theorem reports.'
