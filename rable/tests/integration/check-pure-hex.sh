#!/usr/bin/env bash
# Pure source hex contracts and independent concrete proof cases.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cp -R library/text library/outcome.rb "$tmp/"
cp library/tests/{false_hex_value,false_hex_error,false_hex_format}.rb "$tmp/"
python3 library/tests/hex_cases.py "$tmp"
for file in library/hex_example.rb "$tmp/hex_success_cases.rb" "$tmp/hex_error_cases.rb"; do
    "$driver" verify "$file" --json > "$tmp/result.json"
    python3 - "$file" "$tmp/result.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
assert report["admitted"] is True, (sys.argv[1], report)
print("Verified:", sys.argv[1])
PY
done
for bad in false_hex_value false_hex_error false_hex_format; do
    if "$driver" verify "$tmp/$bad.rb" --json > "$tmp/result.json" 2> "$tmp/error"; then
        echo "accepted false hex claim: $bad" >&2
        exit 1
    fi
    python3 - "$bad" "$tmp/result.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
assert report["admitted"] is False, report
assert report["status"] == "refuted" and report.get("findings"), report
assert all(d["stage"] != "syntax" for d in report.get("diagnostics", [])), report
print("Refuted:", sys.argv[1])
PY
done
echo "PASS pure hexadecimal octet contracts."
