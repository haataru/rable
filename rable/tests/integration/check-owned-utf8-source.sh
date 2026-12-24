#!/usr/bin/env bash
# Exact closed proof and native UTF-8 observation of initialized heap prefixes.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/owned-utf8/main.rb
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

python3 examples/owned-utf8/variants.py "$source" "$tmp"
for file in "$source" "$tmp"/{overlong,truncated,bad-continuation,isolated-continuation}.rb; do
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
    grep -Eq '^rable_buffer_utf8_valid T ' "$tmp/symbols"
    if grep -q '^rable_io_' "$tmp/symbols"; then
        echo "unexpected I/O runtime" >&2
        exit 1
    fi
    test -z "$(nm --format=posix --undefined-only "$tmp/$name")"
    status=0
    "$tmp/$name" || status=$?
    [[ $status == 42 ]]
    status=0
    prlimit --as=524288:524288 -- "$tmp/$name" || status=$?
    [[ $status == 20 ]]
done

for name in valid-not-malformed corrupt-valid wrong-owner deny-is-impossible dropped-owner; do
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
if case == "dropped-owner":
    assert report["status"] == "error", report
    messages = " ".join(d["message"] for d in report["diagnostics"]).lower()
    assert "dropped" in messages or "consumed" in messages, report
else:
    assert report["status"] == "refuted", report
    descriptions = " ".join(f["obligation"] for f in report["findings"])
    assert "UnexpectedReturn" in descriptions, report
    expected = "U8(20)" if case == "deny-is-impossible" else "U8(99)"
    assert expected in descriptions, report
PY
    if "$driver" build "$file" -o "$tmp/$name"; then
        echo "published negative fixture: $name" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$name" ]]
done
echo "PASS five source UTF-8 cases, ten native success/denial observations and five negative admissions."
