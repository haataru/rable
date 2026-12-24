#!/usr/bin/env bash
# Controlled native acceptance of the acyclic read-only file profile.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/readonly-file/main.rb
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

python3 examples/readonly-file/variants.py "$source" "$tmp"
for file in "$source" "$tmp/large-reserve.rb" "$tmp/nul-path.rb" \
    "$tmp/invalid-utf8-path.rb" "$tmp/empty-path.rb" "$tmp/raw-empty-path.rb"; do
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
    if [[ "$name" == main ]]; then
        nm --format=posix --defined-only "$tmp/$name" > "$tmp/symbols"
        objdump -d --disassemble=rable_main "$tmp/$name" > "$tmp/caller"
        python3 - "$tmp/symbols" "$tmp/caller" <<'PY'
import re
import sys
from pathlib import Path
lines = [line.split() for line in Path(sys.argv[1]).read_text().splitlines()]
symbols = {fields[0]: int(fields[2], 16) for fields in lines
           if len(fields) >= 3 and fields[0].startswith("rable_")}
caller = Path(sys.argv[2]).read_text()
assert "<rable_main>:" in caller, caller
addresses = [int(value, 16) for value in re.findall(r"movabs\s+\$0x([0-9a-f]+)", caller)]
def references(name):
    if name not in symbols:
        return 0
    direct = re.findall(r"call\w*\s+[0-9a-f]+ <" + re.escape(name) + r">", caller)
    return addresses.count(symbols[name]) + len(direct)
counts = {name: references(name) for name in (
    "rable_file_open_readonly", "rable_file_read_into", "rable_file_close",
    "rable_io_read_byte", "rable_io_write_byte", "rable_buffer_write_stdout",
)}
assert counts["rable_file_open_readonly"] == 1, counts
assert counts["rable_file_read_into"] == 1, counts
# Static close sites are allocation-denial epilogue and normal epilogue;
# compiler coalescing is fine. Dynamic exact consumption is in the proof.
assert 1 <= counts["rable_file_close"] <= 2, counts
assert counts["rable_io_read_byte"] == counts["rable_io_write_byte"] == 0, counts
assert counts["rable_buffer_write_stdout"] == 0, counts
print("Single native open/read references and consuming close sites:", counts)
PY
    fi
done

# Until the independent machine model admits native file syscalls, validation
# must fail closed instead of running this source against a caller's files.
# Check the boundary only in an empty scratch working directory.
source_abs="$(realpath "$source")"
mkdir "$tmp/validate-cwd"
if (cd "$tmp/validate-cwd" && "$driver" validate "$source_abs") > "$tmp/validate.log" 2>&1; then
    echo "unexpected decoded file validation success" >&2
    exit 1
fi
grep -Eiq 'file|unsupported|decoded' "$tmp/validate.log"
echo "NOTE independent decoded File execution is not admitted."
python3 examples/readonly-file/observe.py "$tmp"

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
assert report["admitted"] is False, report
assert report["status"] in ("error", "refuted", "unknown"), report
diagnostics = report.get("diagnostics", [])
findings = report.get("findings", [])
assert diagnostics or findings, report
# Every mutation is well-formed syntax. It must fail the stricter
# typed/proof schema or its actual obligation, not a typo or missing file.
assert all(d["stage"] != "syntax" for d in diagnostics), report
if sys.argv[2] in ("negative-wrong-bound", "negative-false-contract"):
    assert report["status"] == "refuted" and findings, report
PY
    if "$driver" build "$file" -o "$tmp/$name"; then
        echo "published negative fixture: $name" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$name" ]]
    count=$((count + 1))
done
[[ "$count" == 16 ]]
echo "PASS read-only file source and $count rejected near-miss programs."
