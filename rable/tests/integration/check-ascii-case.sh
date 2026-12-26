#!/usr/bin/env bash
# Exact finite-domain pure scalar helper, checked scalar ABI and decoded models.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/ascii_case.rb
"$driver" verify "$source"
"$driver" build-scalar-object "$source" --entry uppercase_ascii -o "$tmp/upper.o"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/ascii-case/hosted.c "$tmp/upper.o" -o "$tmp/upper"
"$tmp/upper"

cp "$source" "$tmp/ascii_case.rb"
python3 tests/integration/ascii_case_model.py "$driver" "$tmp"

# A changed mapping must refute the ordinary exact contract.
sed 's/return value - 32;/return value - 31;/' "$source" > "$tmp/wrong.rb"
if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/wrong.json"; then
    echo "accepted false byte relation" >&2
    exit 1
fi
python3 - "$tmp/wrong.json" <<'PY'
import json,sys
report=json.load(open(sys.argv[1]))
assert report["status"] == "refuted" and report["admitted"] is False, report
assert not report.get("diagnostics"), report
assert any(f["function"] == "uppercase_ascii" and f["status"] == "refuted"
           for f in report["findings"]), report
PY
if "$driver" build-scalar-object "$tmp/wrong.rb" --entry uppercase_ascii -o "$tmp/unadmitted.o"; then
    echo "emitted object for false byte mapping" >&2
    exit 1
fi
test ! -e "$tmp/unadmitted.o"
