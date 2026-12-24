#!/usr/bin/env bash
# Pure source contracts, concrete source clients, and representative decoded/native execution.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cp -R library/text library/outcome.rb library/bytes.rb "$tmp/"
cp library/tests/{false_scalar_step,false_byte_index,false_byte_copy,aliased_byte_copy,overbound_byte_search,overbound_tagged_search,overbound_byte_copy}.rb "$tmp/"
python3 library/tests/pure_text_cases.py "$tmp"
for file in library/utf8_step_example.rb library/bytes_example.rb "$tmp/utf8_cases.rb" "$tmp/byte_cases.rb"; do
    "$driver" verify "$file" --json > "$tmp/result.json"
    python3 - "$file" "$tmp/result.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
assert report["admitted"] is True, (sys.argv[1], report)
print("Verified:", sys.argv[1])
PY
done
for bad in false_scalar_step false_byte_index false_byte_copy aliased_byte_copy overbound_byte_search overbound_tagged_search overbound_byte_copy; do
    if "$driver" verify "$tmp/$bad.rb" --json > "$tmp/result.json" 2> "$tmp/error"; then
        echo "accepted negative fixture: $bad" >&2
        exit 1
    fi
    python3 - "$bad" "$tmp/result.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
assert report["admitted"] is False, report
assert all(d["stage"] != "syntax" for d in report.get("diagnostics", [])), report
if sys.argv[1] != "aliased_byte_copy":
    assert report["status"] == "refuted" and report.get("findings"), report
else:
    assert report["status"] == "error" and report.get("diagnostics"), report
print("Rejected:", sys.argv[1])
PY
done
"$driver" validate library/utf8_step_example.rb
"$driver" validate library/bytes_example.rb
echo "PASS pure Unicode cursor and byte-sequence contracts."
