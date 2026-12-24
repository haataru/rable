#!/usr/bin/env bash
# Pure logical contract model; no executable source or target artifact.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
lean_bin="${LEAN:-lean}"
cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.19.0,"* ]]
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

if ! "$lean_bin" -DwarningAsError=true ResourceCallFrame.lean > "$tmp/report" 2>&1; then
    cat "$tmp/report" >&2
    exit 1
fi
cat "$tmp/report"
awk '
    $0 !~ /^.ResourceCallFrame\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 33) exit 1 }
' "$tmp/report"
echo "Independent abstract resource-call frame: 33 checked theorem reports."
