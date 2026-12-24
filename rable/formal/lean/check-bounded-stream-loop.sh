#!/usr/bin/env bash
# Independent first bounded stream-loop abstraction.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
lean_bin="${LEAN:-lean}"

cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0 (see lean-toolchain)." >&2
    exit 1
fi
if ! lean_output="$("$lean_bin" -DwarningAsError=true BoundedStreamLoopModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.BoundedStreamLoopModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 28) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

echo "Independent bounded stream-loop check passed: 28 Lean theorems."

# Lean-only is the default used by CI. The optional paired run exercises
# the actual bounded-stream source and its admission/native/decoded checks.
case "${1:---lean-only}" in
    --lean-only)
        [[ $# -le 1 ]]
        ;;
    --with-native)
        [[ $# -eq 2 || $# -eq 3 ]] || {
            echo "Usage: $0 --with-native ABSOLUTE_DRIVER [RABLE_SOURCE_ROOT]" >&2
            exit 64
        }
        driver="$(realpath "$2")"
        root="$(realpath "${3:-$here/../..}")"
        [[ -x "$driver" ]]
        bash "$root/tests/integration/check-bounded-stream-source.sh" "$driver" validate
        echo "Independent bounded stream-loop theorems and actual source acceptance passed."
        ;;
    *)
        echo "Usage: $0 [--lean-only | --with-native ABSOLUTE_DRIVER [RABLE_SOURCE_ROOT]]" >&2
        exit 64
        ;;
esac
