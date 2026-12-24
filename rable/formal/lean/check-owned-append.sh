#!/usr/bin/env bash
# Independent finite-state append model; its imported UTF-8 module is rebuilt
# from source in a fresh directory, rather than trusting a cached olean.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
lean_bin="${LEAN:-lean}"
cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.19.0,"* ]]
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

check_reports() {
    local module="$1" expected="$2" log="$3"
    awk -v module="$module" -v expected="$expected" '
        $0 !~ ("^." module "\\.[A-Za-z0-9_]+. ") { bad=1; next }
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
        END { if (bad || count != expected) exit 1 }
    ' "$log"
}

if ! "$lean_bin" -DwarningAsError=true -o "$tmp/Utf8OwnerModel.olean" Utf8OwnerModel.lean > "$tmp/utf8.log" 2>&1; then
    cat "$tmp/utf8.log" >&2
    exit 1
fi
check_reports Utf8OwnerModel 33 "$tmp/utf8.log"
export LEAN_PATH="$tmp"
if ! "$lean_bin" -DwarningAsError=true OwnedAppendModel.lean > "$tmp/append.log" 2>&1; then
    cat "$tmp/append.log" >&2
    exit 1
fi
cat "$tmp/append.log"
check_reports OwnedAppendModel 19 "$tmp/append.log"
echo "Independent owned append model: 19 theorems, plus 33 rebuilt UTF-8 dependency theorems."
