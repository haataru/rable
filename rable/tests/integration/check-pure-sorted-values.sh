#!/usr/bin/env bash
# Pure source verification of sorted collection and independent data cases.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cp library/sorted_values.rb "$tmp/"
python3 -B library/tests/sorted_value_cases.py "$tmp"
for file in library/sorted_values_example.rb "$tmp/sorted_small_cases.rb" "$tmp/sorted_extrema_cases.rb"; do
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
for file in "$tmp"/negative_sorted_*.rb; do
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
assert not report.get("diagnostics"), report
if sys.argv[1] == "negative_sorted_capacity":
    # The monomorphized N=9 specialization has a contradictory entry
    # precondition N<=8. It must remain outside the admitted profile;
    # the current solver deliberately reports Unknown rather than a
    # fabricated counterexample for that vacuous function.
    assert report["status"] == "unknown", report
    assert any(f["status"] == "unknown" and "lower_bound" in f["function"] and
               f["obligation"] == "contradictory entry assumptions (vacuous precondition)"
               for f in report.get("findings", [])), report
else:
    assert report["status"] == "refuted" and report.get("findings"), report
print(sys.argv[1]+":", report["status"])
PY
    count=$((count + 1))
done
[[ "$count" == 14 ]]
# The new method is checked on concrete native calls, retaining the free API.
cp library/tests/sorted_methods_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/sorted_methods_probe.rb" --entry select_field -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/sorted_methods_cases.py "$tmp/probe.so"

for file in "$tmp"/negative_sorted_method_*.rb; do
    if "$driver" build "$file" -o "$tmp/unadmitted" > "$tmp/build_error" 2>&1; then
        echo "built invalid method client: $file" >&2
        exit 1
    fi
    [[ ! -e "$tmp/unadmitted" ]]
done
echo "PASS pure sorted collection contracts and independent bisect cases."
