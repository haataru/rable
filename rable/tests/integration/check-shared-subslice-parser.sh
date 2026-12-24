#!/usr/bin/env bash
# Checked pure nested parser and direct shared subslice arguments.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/shared-subslices/window_parser.rb
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

"$driver" verify "$source" --json > "$tmp/main.json"
python3 - "$tmp/main.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is True, report
PY
"$driver" validate "$source"
"$driver" build "$source" -o "$tmp/parser"
readelf -W -h "$tmp/parser" > "$tmp/header"
readelf -W -l "$tmp/parser" > "$tmp/segments"
grep -Eq '^  Class:[[:space:]]+ELF64$' "$tmp/header"
grep -Eq '^  Type:[[:space:]]+EXEC' "$tmp/header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' "$tmp/header"
if grep -q INTERP "$tmp/segments"; then
    echo "unexpected dynamic interpreter" >&2
    exit 1
fi
test -z "$(nm --format=posix --undefined-only "$tmp/parser")"
nm --format=posix --defined-only "$tmp/parser" > "$tmp/symbols"
if grep -Eq '^rable_(buffer|file|io)_' "$tmp/symbols"; then
    echo "unexpected effectful runtime in pure parser" >&2
    exit 1
fi
status=0
"$tmp/parser" > "$tmp/stdout" 2> "$tmp/stderr" || status=$?
[[ "$status" == 42 && ! -s "$tmp/stdout" && ! -s "$tmp/stderr" ]]
python3 tests/spec/shared-subslice-window/oracle.py
python3 examples/shared-subslices/variants.py "$source" "$tmp"

count=0
for file in "$tmp"/negative-*.rb; do
    name="$(basename "$file" .rb)"
    if "$driver" verify "$file" --json > "$tmp/$name.json" 2> "$tmp/$name.log"; then
        echo "accepted negative fixture: $name" >&2
        exit 1
    fi
    python3 - "$tmp/$name.json" "$name" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
name = sys.argv[2]
assert report["admitted"] is False, report
diagnostics = report.get("diagnostics", [])
findings = report.get("findings", [])
assert all(d["stage"] != "syntax" for d in diagnostics), report
typed = {
    "negative-stored-child", "negative-mutable-child",
    "negative-exclusive-parent", "negative-signed-coordinate",
    "negative-escape-child",
}
if name in typed:
    assert report["status"] == "error" and diagnostics, report
else:
    # Modular replay may fail to validate a countermodel. In that case
    # Unknown must not admit code or be described as a concrete refutation.
    if name == "negative-wrong-relative-contract":
        assert report["status"] in ("refuted", "unknown") and findings, report
    else:
        assert report["status"] == "refuted" and findings, report
print(f"{name}: {report['status']}")
PY
    if "$driver" build "$file" -o "$tmp/$name"; then
        echo "published negative fixture: $name" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$name" ]]
    count=$((count + 1))
done
[[ "$count" == 16 ]]
echo "PASS pure shared-subslice parser, native/decoded result42 and 16 rejected near misses."
