#!/usr/bin/env bash
# Verify ordinary source contracts and concrete data-only clients.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cp library/byte_ranges.rb "$tmp/"
cp library/tests/{false_fill_range_frame,false_reverse_range_value,false_invalid_range_frame,overbound_byte_range,overbound_reverse_range}.rb "$tmp/"
python3 library/tests/byte_range_cases.py "$tmp"

for file in library/byte_ranges_example.rb "$tmp/byte_range_cases.rb"; do
    if ! "$driver" verify "$file" --json > "$tmp/result.json"; then
        cat "$tmp/result.json" >&2
        exit 1
    fi
    python3 - "$file" "$tmp/result.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
assert report["admitted"] is True, (sys.argv[1], report)
print("Verified:", sys.argv[1])
PY
done

for name in false_fill_range_frame false_reverse_range_value false_invalid_range_frame overbound_byte_range overbound_reverse_range; do
    if "$driver" verify "$tmp/$name.rb" --json > "$tmp/result.json" 2> "$tmp/error"; then
        echo "accepted negative fixture: $name" >&2
        exit 1
    fi
    python3 - "$name" "$tmp/result.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
assert report["admitted"] is False, report
assert report["status"] == "refuted" and report.get("findings"), report
assert not report.get("diagnostics"), report
print("Refuted:", sys.argv[1])
PY
done
echo "PASS pure byte range contracts and independent data cases."
