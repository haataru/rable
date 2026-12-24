#!/usr/bin/env bash
# End-to-end typed bulk loop; decoded validation is a separate check.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
mode="${2:-native-only}"
[[ "$mode" == native-only || "$mode" == validate ]]
source=examples/bulk-stream/main.rb
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

python3 examples/bulk-stream/variants.py "$source" "$tmp"
for file in "$source" "$tmp/bound-64.rb" "$tmp/bound-0.rb"; do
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
    test -z "$(nm --format=posix --undefined-only "$tmp/$name")"
    if [[ "$name" != bound-0 ]]; then
        # Positive-bound programs must have a real machine back edge and a
        # single bulk-read call site, not literal copies of the body.
        nm --format=posix --defined-only "$tmp/$name" > "$tmp/symbols"
        objdump -d --disassemble=rable_main "$tmp/$name" > "$tmp/caller"
        python3 - "$tmp/symbols" "$tmp/caller" "$name" <<'PY'
import re
import sys
from pathlib import Path
lines = [line.split() for line in Path(sys.argv[1]).read_text().splitlines()]
reads = [int(fields[2], 16) for fields in lines
         if len(fields) >= 3 and fields[0] == "rable_buffer_read_stdin"]
assert len(reads) == 1, reads
caller = Path(sys.argv[2]).read_text()
assert "<rable_main>:" in caller, caller
addresses = [int(value, 16) for value in re.findall(r"movabs\s+\$0x([0-9a-f]+)", caller)]
direct = re.findall(r"call\w*\s+[0-9a-f]+ <rable_buffer_read_stdin>", caller)
assert addresses.count(reads[0]) + len(direct) == 1, caller
branches = re.findall(r"^\s*([0-9a-f]+):.*\bj\w*\s+([0-9a-f]+)\s+<", caller, re.M)
assert any(int(target, 16) < int(origin, 16) for origin, target in branches), caller
print(f"Single native bulk-read reference and machine back edge in {sys.argv[3]}.")
PY
    fi
    if [[ "$mode" == validate ]]; then
        "$driver" validate "$file"
    fi
done
if [[ "$mode" != validate ]]; then
    echo "NOTE native-only run; decoded validation not requested."
fi
python3 tests/spec/stream-validator/oracle.py
python3 tests/spec/bulk-stream-prefix/observe-native.py "$tmp/bound-64" "$tmp/bound-0" "$tmp/main"

count=0
for file in "$tmp"/negative-*.rb; do
    name="$(basename "$file" .rb)"
    if "$driver" verify "$file" --json > "$tmp/$name.json" 2> "$tmp/$name.log"; then
        echo "accepted negative fixture: $name" >&2
        exit 1
    fi
    python3 - "$tmp/$name.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is False, report
assert report["status"] in ("error", "refuted", "unknown"), report
diagnostics = report.get("diagnostics", [])
findings = report.get("findings", [])
assert diagnostics or findings, report
# Every mutation is well-formed syntax. It must fail the stricter
# typed/proof schema or its actual obligation, not a typo or missing file.
assert all(d["stage"] != "syntax" for d in diagnostics), report
PY
    if "$driver" build "$file" -o "$tmp/$name"; then
        echo "published negative fixture: $name" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$name" ]]
    count=$((count + 1))
done
[[ "$count" == 19 ]]
echo "PASS bounded bulk source and $count rejected near-miss programs."
