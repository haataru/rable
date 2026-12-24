#!/usr/bin/env bash
# Typed ownership retag of an initialized byte buffer and its reverse.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/owned-string/main.rb
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

"$driver" verify "$source" --json > "$tmp/verify.json"
python3 - "$tmp/verify.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is True, report
PY
"$driver" build "$source" -o "$tmp/program"
readelf -W -h "$tmp/program" > "$tmp/header"
readelf -W -l "$tmp/program" > "$tmp/segments"
grep -Eq '^  Class:[[:space:]]+ELF64$' "$tmp/header"
grep -Eq '^  Type:[[:space:]]+EXEC' "$tmp/header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' "$tmp/header"
if grep -q INTERP "$tmp/segments"; then
    echo "unexpected dynamic interpreter" >&2
    exit 1
fi
nm --format=posix --defined-only "$tmp/program" > "$tmp/symbols"
grep -Eq '^rable_buffer_utf8_valid T ' "$tmp/symbols"
if grep -Eq '^rable_(io|string)_' "$tmp/symbols"; then
    echo "unexpected extra runtime" >&2
    exit 1
fi
test -z "$(nm --format=posix --undefined-only "$tmp/program")"

# The only allocating source operation is the single explicit reserve.
# Inspect the actual emitted caller for references to the allocator exports
# (the current Cranelift lowering uses movabs + indirect calls). Conversion
# and reverse conversion must not introduce another new/grow call site.
objdump -d --disassemble=rable_main "$tmp/program" > "$tmp/caller"
python3 - "$tmp/symbols" "$tmp/caller" <<'PY'
import re
import sys
from pathlib import Path
symbols = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    fields = line.split()
    if len(fields) >= 3 and fields[0] in ("rable_buffer_new", "rable_buffer_grow"):
        symbols[fields[0]] = int(fields[2], 16)
assert len(symbols) == 2, symbols
caller = Path(sys.argv[2]).read_text()
assert "<rable_main>:" in caller, caller
addresses = [int(value, 16) for value in re.findall(r"movabs\s+\$0x([0-9a-f]+)", caller)]
counts = {
    name: addresses.count(address) + len(re.findall(r"call\w*\s+[0-9a-f]+ <" + name + r">", caller))
    for name, address in symbols.items()
}
assert counts["rable_buffer_new"] == 1, counts
assert counts["rable_buffer_grow"] <= 1, counts
print("Single reserve in emitted caller:", counts)
PY

status=0
"$tmp/program" || status=$?
[[ $status == 42 ]]
# One live 1 MiB mapping fits, whereas a second full owner allocation would
# exceed this address-space cap. This supports (does not prove) no-copy retag.
status=0
prlimit --as=1572864:1572864 -- "$tmp/program" || status=$?
[[ $status == 42 ]]
status=0
prlimit --as=524288:524288 -- "$tmp/program" || status=$?
[[ $status == 20 ]]
"$driver" validate "$source"

python3 examples/owned-string/variants.py "$source" "$tmp"
# Exercise actual release while a nonempty allocation is still typed String.
"$driver" verify "$tmp/direct-drop.rb"
"$driver" build "$tmp/direct-drop.rb" -o "$tmp/direct-drop"
status=0
"$tmp/direct-drop" || status=$?
[[ $status == 42 ]]
status=0
prlimit --as=524288:524288 -- "$tmp/direct-drop" || status=$?
[[ $status == 20 ]]
for name in malformed-conversion old-byte-owner raw-push-on-string old-string-owner dropped-string; do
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
if case == "malformed-conversion":
    assert report["status"] == "refuted", report
    descriptions = " ".join(f["obligation"] for f in report["findings"]).lower()
    assert "utf8" in descriptions or "utf-8" in descriptions or "string" in descriptions, report
else:
    assert report["status"] == "error", report
    messages = " ".join(d["message"] for d in report["diagnostics"]).lower()
    if case in ("old-byte-owner", "old-string-owner"):
        assert "useaftermove" in messages or "moved" in messages, report
    elif case == "dropped-string":
        assert "dropped" in messages or "closedstorage" in messages, report
    else:
        assert "string" in messages or "type" in messages or "vec" in messages, report
        assert all(d["stage"] != "syntax" for d in report["diagnostics"]), report
PY
    if "$driver" build "$file" -o "$tmp/$name"; then
        echo "published negative fixture: $name" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$name" ]]
done
echo "PASS typed String retag, reverse raw mutation, native capacity outcomes, and five negative admissions."
