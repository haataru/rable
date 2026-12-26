#!/usr/bin/env bash
# Independent bounded multi-line composition; imports checked component models.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_bin="${LEAN:-lean}"
cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.19.0,"* ]] || { echo 'Expected Lean 4.19.0.' >&2; exit 1; }
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
# Compile fresh checked imports in a private temporary directory, never accept
# preexisting olean files. Also check the component theorem axiom reports.
bash "$here/check-bounded-line-byte-packing.sh"
bash "$here/check-bounded-report-write.sh"
"$lean_bin" -DwarningAsError=true -o "$work/BoundedLineBytePacking.olean" BoundedLineBytePacking.lean >/dev/null
"$lean_bin" -DwarningAsError=true -o "$work/BoundedReportWrite.olean" BoundedReportWrite.lean >/dev/null
if ! lean_output="$(LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true BoundedMultiLine.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.BoundedMultiLine\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 26) exit 1 }
'; then
    echo 'Unexpected Lean axiom or missing theorem report.' >&2
    exit 1
fi
echo 'Independent bounded multi-line composition: 26 theorems checked.'
