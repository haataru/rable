#!/usr/bin/env bash
# Four independent owned byte buffers and conditional growth in real source.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/four-owner-record/main.rb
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
readelf -W -l "$tmp/program" > "$tmp/segments"
if grep -q INTERP "$tmp/segments"; then
    echo "unexpected dynamic interpreter" >&2
    exit 1
fi
readelf -W -h "$tmp/program" > "$tmp/header"
grep -Eq '^  Class:[[:space:]]+ELF64$' "$tmp/header"
grep -Eq '^  Type:[[:space:]]+EXEC' "$tmp/header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' "$tmp/header"
nm --format=posix --defined-only "$tmp/program" > "$tmp/symbols"
for symbol in rable_buffer_new rable_buffer_grow rable_buffer_push rable_buffer_read rable_buffer_len rable_buffer_release; do
    grep -Eq "^$symbol T " "$tmp/symbols"
done
if grep -q '^rable_io_' "$tmp/symbols"; then
    echo "unexpected I/O runtime in allocation-only artifact" >&2
    exit 1
fi
test -z "$(nm --format=posix --undefined-only "$tmp/program")"

# Normal native execution returns the retained payload value. Linux actual
# denial after allocating all four small buffers must return 20, not a
# first-allocation denial or an invalid read.
status=0
"$tmp/program" || status=$?
[[ $status == 42 ]]
status=0
prlimit --as=524288:524288 -- "$tmp/program" || status=$?
[[ $status == 20 ]]
"$driver" validate "$source"

# Generate near-miss programs from the canonical fixture. Index 1 is valid
# for the two-byte payload but not in the one-byte metadata owner.
sed 's/vec_at(\&work, 1)/vec_at(\&metadata, 1)/' "$source" > "$tmp/cross-owner-bounds.rb"
sed 's/ || result == 20//' "$source" > "$tmp/deny-is-impossible.rb"
sed '/vec_drop(metadata);/d' "$source" > "$tmp/missing-cleanup.rb"
sed 's/vec_at(\&work, 0)/vec_at(\&payload_buffer, 0)/' "$source" > "$tmp/use-after-move.rb"

for bad in cross-owner-bounds deny-is-impossible missing-cleanup use-after-move; do
    src="$tmp/$bad.rb"
    if "$driver" verify "$src" --json > "$tmp/$bad.json" 2> "$tmp/$bad.log"; then
        echo "accepted negative fixture: $bad" >&2
        exit 1
    fi
    python3 - "$tmp/$bad.json" "$bad" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is False, report
case = sys.argv[2]
if case in ("cross-owner-bounds", "deny-is-impossible"):
    assert report["status"] == "refuted", report
    descriptions = " ".join(f["obligation"] for f in report["findings"])
    expected = "OutOfBounds" if case == "cross-owner-bounds" else "UnexpectedReturn"
    assert expected in descriptions, report
else:
    assert report["status"] == "error", report
    messages = " ".join(d["message"] for d in report["diagnostics"])
    expected = "OutstandingOwners" if case == "missing-cleanup" else "UseAfterMove"
    assert expected in messages, report
PY
    if "$driver" build "$src" -o "$tmp/$bad"; then
        echo "published negative fixture: $bad" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$bad" ]]
done
echo "PASS four native owners, growth success and actual partial denial, exact frame, and four negative admission cases."
