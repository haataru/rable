#!/usr/bin/env bash
# Exact verified streaming summaries and independent full-width native results.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/summary_example.rb
"$driver" verify "$source"
"$driver" build "$source" -o "$tmp/example"
code=0
"$tmp/example" || code=$?
[[ $code == 39 ]]
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 39, [0-9]+ instructions, bits 0x0000000000000027\)' "$tmp/model"
cp library/summary.rb library/tests/summary_probe.rb "$tmp/"
for entry in append_probe batch_probe; do
    "$driver" build-scalar-object "$tmp/summary_probe.rb" --entry "$entry" -o "$tmp/$entry.o"
    cc -shared -Wl,-z,noexecstack "$tmp/$entry.o" -o "$tmp/$entry.so"
done
python3 library/tests/summary_cases.py "$tmp/append_probe.so" "$tmp/batch_probe.so"

for scenario in false_extrema overflow_sum overflow_count; do
    case "$scenario" in
      false_extrema) expr='merge(one(8), one(12))'; field='state.minimum'; claim=12;;
      overflow_sum) expr='merge(one(18446744073709551615), one(1))'; field='state.sum'; claim=0;;
      overflow_count) expr='merge(new Summary { count:18446744073709551615,sum:0,minimum:0,maximum:0 }, one(0))'; field='state.count'; claim=0;;
    esac
    cat > "$tmp/$scenario.rb" <<EOF
mod summary;
use crate::summary::Summary;
use crate::summary::one;
use crate::summary::merge;
#[verified]
#[total]
fn main() -> u64 ensures { result == $claim } {
    let next = $expr;
    return next.$field;
}
EOF
    if "$driver" verify "$tmp/$scenario.rb" --json > "$tmp/refutation"; then
        echo "accepted invalid $scenario" >&2; exit 1
    fi
    python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    r = json.load(f)
assert not r["admitted"] and r["status"] == "refuted" and not r.get("diagnostics"), r
assert any(f["function"] == "main" and f["status"] == "refuted" for f in r["findings"]), r
PY
    if "$driver" build "$tmp/$scenario.rb" -o "$tmp/unadmitted" > "$tmp/error" 2>&1; then
        echo "built invalid $scenario" >&2; exit 1
    fi
    [[ ! -e "$tmp/unadmitted" ]]
    echo "PASS: $scenario refuted; no ELF emitted"
done
