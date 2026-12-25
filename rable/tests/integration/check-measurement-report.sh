#!/usr/bin/env bash
# End-to-end ordinary measurement application; no host API or special backend.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# Independent list-based report oracle. Source code performs verified
# binary search and shifts; this oracle uses sorting, remove and count.
python3 - "$tmp" <<'PY'
from bisect import bisect_left, bisect_right
from pathlib import Path
import sys

dst = Path(sys.argv[1])
a = sorted([75, -5, 10, 10])
assert len(a) == 4  # the subsequent 42 is refused at capacity
a.remove(75)
b = sorted([-32768, 32767, 0, 100])
assert 7 not in b
e = []

def stats(data, needle, absent):
    first = bisect_left(data, needle)
    past = bisect_right(data, needle)
    if not data:
        return (False, 0, absent, absent, absent, first, past, 0)
    return (True, len(data), data[0], data[(len(data)-1)//2], data[-1],
            first, past, data.count(needle))

ra = stats(a, 10, 0)
rb = stats(b, 7, -99)
re = stats(e, 10, -99)
assert ra == (True, 3, -5, 10, 10, 1, 3, 2)
assert rb == (True, 4, -32768, 0, 32767, 2, 2, 0)
assert re == (False, 0, -99, -99, -99, 0, 0, 0)
samples = sum(r[1] for r in (ra, rb, re))
matches = sum(r[7] for r in (ra, rb, re))
width = max(a+b)-min(a+b)
value = (samples | (matches << 8) | ((ra[3]+32768) << 16) |
         ((rb[3]+32768) << 32) | (width << 48))
(dst/"expected").write_text(f"0x{value:016x} {samples}\n", encoding="utf-8")
source = Path("library/measurement_report.rb").read_text(encoding="utf-8")
mutations = {
    "batch_one": ("assert(!full.accepted && full.state.used == 4);",
                  "assert(full.accepted && full.state.used == 4);"),
    "batch_two": ("r.median == 0 && r.median_index == 1",
                  "r.median == 100 && r.median_index == 1"),
    "empty_batch": ("assert(r.match_first == 0 && r.match_past == 0 && r.matches == 0);",
                    "assert(r.match_first == 0 && r.match_past == 0 && r.matches == 4);"),
}
for name,(correct, wrong) in mutations.items():
    assert source.count(correct) == 1, name
    (dst/f"{name}.rb").write_text(source.replace(correct, wrong), encoding="utf-8")
PY
read -r expected_bits expected_exit < "$tmp/expected"
cp library/sorted_values.rb "$tmp/"
file=library/measurement_report.rb
"$driver" verify "$file" --json > "$tmp/proof.json"
python3 - "$tmp/proof.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[1], encoding="utf-8"))
assert report["admitted"] is True and report["status"] == "verified", report
assert not report.get("diagnostics") and all(f["status"] == "proved" for f in report["findings"]), report
required = {"summarize", "clean_one", "batch_one", "batch_two", "empty_batch", "main"}
assert required <= {f["function"] for f in report["findings"]}, report
print("Verified ordinary measurement report:", len(report["findings"]), "proof findings")
PY

"$driver" build "$file" -o "$tmp/report"
status=0
"$tmp/report" || status=$?
[[ "$status" == "$expected_exit" ]]
status=0
"$driver" run "$file" > "$tmp/run.log" 2>&1 || status=$?
[[ "$status" == "$expected_exit" ]]
grep -F "MIR and native exit agree: $expected_exit" "$tmp/run.log"
"$driver" validate "$file" > "$tmp/validate.log" 2>&1
grep -E "MIR and decoded ELF model agree on full return \\(exit $expected_exit, [0-9]+ instructions, bits $expected_bits\\)" "$tmp/validate.log"
grep -F "MIR and native exit agree: $expected_exit" "$tmp/validate.log"

for name in batch_one batch_two empty_batch; do
    if "$driver" verify "$tmp/$name.rb" --json > "$tmp/failure.json"; then
        echo "accepted false measurement report: $name" >&2
        exit 1
    fi
    python3 - "$name" "$tmp/failure.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
assert report["status"] == "refuted" and report["admitted"] is False, report
assert not report.get("diagnostics"), report
assert any(f["function"] == sys.argv[1] and f["status"] == "refuted"
           for f in report["findings"]), report
print(sys.argv[1]+": exact false claim refuted")
PY
    if "$driver" build "$tmp/$name.rb" -o "$tmp/unadmitted" > "$tmp/error" 2>&1; then
        echo "built false measurement report: $name" >&2
        exit 1
    fi
    [[ ! -e "$tmp/unadmitted" ]]
done
echo "PASS measurement report: full modeled bits $expected_bits, native exit $expected_exit."
