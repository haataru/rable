#!/usr/bin/env bash
# Proof-only ghost structural equality; do not build or execute these sources.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
source=library/record_deque_example.rb
spec=tests/spec/record-deque
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cp library/{outcome,bounded_deque}.rb "$tmp/"
python3 "$spec/oracle.py" "$source" "$tmp"
for file in "$source" "$tmp/record_deque_cases.rb"; do
    if ! "$driver" verify "$file" --json > "$tmp/result.json"; then
        cat "$tmp/result.json" >&2
        exit 1
    fi
    python3 - "$file" "$tmp/result.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
assert report["admitted"] is True and report["status"] == "verified", report
assert report["findings"] and all(f["status"] == "proved" for f in report["findings"]), report
print("Verified:", sys.argv[1], f"({len(report['findings'])} proved findings)")
PY
done

count=0
for file in "$tmp"/negative-*.rb; do
    name="$(basename "$file" .rb)"
    if "$driver" verify "$file" --json > "$tmp/result.json" 2> "$tmp/error"; then
        echo "accepted negative fixture: $name" >&2
        exit 1
    fi
    python3 - "$name" "$tmp/result.json" <<'PY'
import json
import sys
report = json.load(open(sys.argv[2], encoding="utf-8"))
name = sys.argv[1]
assert report["admitted"] is False, report
diagnostics = report.get("diagnostics", [])
findings = report.get("findings", [])
typed = {
    "negative-ghost_nominal_mismatch": "expected Record",
    "negative-runtime_record_equality": "Eq cannot compare",
    "negative-record_abi_overflow": "exceeds 32 flattened ABI words",
}
refuted = {
    "negative-false_nested_payload", "negative-false_nested_physical_frame",
    "negative-ghost_comparator_missing_leaf", "negative-direct_absent_payload",
}
if name in typed:
    assert report["status"] == "error" and diagnostics, report
    assert all(d["stage"] == "MIR" for d in diagnostics), report
    assert any(typed[name] in d["message"] for d in diagnostics), report
elif name == "negative-inactive_payload":
    # The independent empty descriptor case proves that peek(0) is None.
    # An unguarded modular payload may be rejected without a validated
    # countermodel. Do not equate that exact Unknown to a refutation.
    assert report["status"] in ("unknown", "refuted"), report
    assert not diagnostics and any(
        f["function"] == "main" and
        ("expression definedness" in f["obligation"] or "Payload" in f["obligation"]) and
        f["status"] == report["status"] for f in findings), report
else:
    assert name in refuted and report["status"] == "refuted", report
    assert not diagnostics and any(f["status"] == "refuted" for f in findings), report
print(f"{name}: {report['status']}")
PY
    count=$((count + 1))
done
[[ "$count" == 8 ]]
echo "PASS proof-only record-valued deque contracts, exact frames and eight negative cases."
