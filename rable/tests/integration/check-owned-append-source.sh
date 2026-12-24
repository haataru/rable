#!/usr/bin/env bash
# Exact closed proof plus native fallible same-kind append.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/owned-append/main.rb
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

for file in "$source" examples/owned-append/empty.rb; do
    name="$(basename "$file" .rb)"
    "$driver" verify "$file" --json > "$tmp/$name.json"
    python3 - "$tmp/$name.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is True, report
PY
    "$driver" build "$file" -o "$tmp/$name"
    readelf -W -h "$tmp/$name" > "$tmp/header"
    readelf -W -l "$tmp/$name" > "$tmp/segments"
    grep -Eq '^  Class:[[:space:]]+ELF64$' "$tmp/header"
    grep -Eq '^  Type:[[:space:]]+EXEC' "$tmp/header"
    grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' "$tmp/header"
    if grep -q INTERP "$tmp/segments"; then
        echo "unexpected dynamic interpreter" >&2
        exit 1
    fi
    nm --format=posix --defined-only "$tmp/$name" > "$tmp/symbols"
    grep -Eq '^rable_buffer_append_from T ' "$tmp/symbols"
    if grep -Eq '^rable_(io|string)_' "$tmp/symbols"; then
        echo "unexpected extra runtime" >&2
        exit 1
    fi
    test -z "$(nm --format=posix --undefined-only "$tmp/$name")"
    status=0
    "$tmp/$name" || status=$?
    [[ $status == 42 ]]
    status=0
    prlimit --as=524288:524288 -- "$tmp/$name" || status=$?
    [[ $status == 20 ]]
    "$driver" validate "$file"
done

# Seek a page-aligned address-space limit that admits initial preparation
# but denies at least one append's temporary allocation. Host stack/mapping
# sizes vary: if no such narrow window exists, report that explicitly.
growth_denied=0
for ((limit=1048576; limit<=1572864; limit+=4096)); do
    status=0
    prlimit --as="$limit:$limit" -- "$tmp/main" || status=$?
    case "$status" in
        20|42) ;;
        21|22|23)
            growth_denied=1
            printf 'Native append denial observed: limit=%s exit=%s\n' "$limit" "$status"
            break
            ;;
        *)
            echo "unexpected native result $status at limit $limit" >&2
            exit 1
            ;;
    esac
done
if [[ "$growth_denied" == 0 ]]; then
    echo "NOTE no native append-growth denial window observed; both ordinary denial branches remain proof-explored."
fi

python3 examples/owned-append/variants.py "$source" "$tmp"
for name in self-alias mixed-owner-types false-denial-contract old-byte-owner raw-mutation-of-string; do
    file="$tmp/$name.rb"
    if "$driver" verify "$file" --json > "$tmp/$name.json" 2> "$tmp/$name.log"; then
        echo "accepted negative fixture: $name" >&2
        exit 1
    fi
    python3 - "$tmp/$name.json" "$name" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is False, report
case = sys.argv[2]
if case == "false-denial-contract":
    assert report["status"] == "refuted", report
    descriptions = " ".join(f["obligation"] for f in report["findings"])
    assert "UnexpectedReturn" in descriptions and "U8(21)" in descriptions, report
else:
    assert report["status"] == "error", report
    messages = " ".join(d["message"] for d in report["diagnostics"]).lower()
    assert all(d["stage"] != "syntax" for d in report["diagnostics"]), report
    if case == "self-alias":
        assert "alias" in messages or "distinct" in messages, report
    elif case == "old-byte-owner":
        assert "useaftermove" in messages or "moved" in messages, report
    else:
        assert "type mismatch" in messages or "kind" in messages, report
PY
    if "$driver" build "$file" -o "$tmp/$name"; then
        echo "published negative fixture: $name" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$name" ]]
done
echo "PASS same-kind append of populated and empty owners, native allocation outcomes and five negative admissions."
