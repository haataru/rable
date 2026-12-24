#!/usr/bin/env bash
# Verify ordinary value-only deque contracts and independent proof clients.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cp library/{bounded_deque,outcome}.rb "$tmp/"
python3 library/tests/deque_cases.py "$tmp"
for file in library/bounded_deque_example.rb "$tmp/deque_cases.rb" "$tmp/deque_widths.rb"; do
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

count=0
for file in "$tmp"/negative_deque_*.rb; do
    name="$(basename "$file" .rb)"
    if "$driver" verify "$file" --json > "$tmp/result.json" 2> "$tmp/error"; then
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
    count=$((count + 1))
done
[[ "$count" == 7 ]]
echo "PASS pure bounded deque contracts and independent descriptor cases."
