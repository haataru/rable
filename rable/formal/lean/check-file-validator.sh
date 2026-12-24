#!/usr/bin/env bash
# Independent file-validator composition; rebuild both dependency models.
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

for module in Utf8OwnerModel ReadonlyFileModel; do
    if ! "$lean_bin" -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean" > "$tmp/$module.log" 2>&1; then
        cat "$tmp/$module.log" >&2
        exit 1
    fi
done
check_reports Utf8OwnerModel 33 "$tmp/Utf8OwnerModel.log"
check_reports ReadonlyFileModel 44 "$tmp/ReadonlyFileModel.log"
export LEAN_PATH="$tmp"
if ! "$lean_bin" -DwarningAsError=true FileValidatorModel.lean > "$tmp/validator.log" 2>&1; then
    cat "$tmp/validator.log" >&2
    exit 1
fi
cat "$tmp/validator.log"
check_reports FileValidatorModel 59 "$tmp/validator.log"
echo "Independent file-validator composition: 59 theorems, plus 77 rebuilt dependency theorems."
