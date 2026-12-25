#!/usr/bin/env bash
# End-to-end counter, interval and summary composition.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/active_time_report.rb
expected=$(python3 library/tests/active_time_cases.py --report)
printf -v bits '%016x' "$expected"
expected_exit=$((expected & 255))
"$driver" verify "$source"
"$driver" build "$source" -o "$tmp/example"
code=0
"$tmp/example" || code=$?
[[ $code == "$expected_exit" ]]
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E "MIR and decoded ELF model agree on full return \(exit $expected_exit, [0-9]+ instructions, bits 0x$bits\)" "$tmp/model"

cp library/{counter,intervals,active_ticks}.rb library/tests/active_ticks_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/active_ticks_probe.rb" --entry activity_probe -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/active_time_cases.py "$tmp/probe.so"

for scenario in beyond_end missed_wrap reversed_window; do
    case "$scenario" in
      beyond_end) args='10,18,255,5,20'; claim='result == 15'; field='active';;
      missed_wrap) args='250,10,255,2,12'; claim='result == 0'; field='elapsed';;
      reversed_window) args='10,18,255,20,5'; claim=true; field='active';;
    esac
    cat > "$tmp/$scenario.rb" <<EOF
mod counter;
mod intervals;
mod active_ticks;
use crate::active_ticks::account;
#[verified]
#[total]
fn main() -> u64 ensures { $claim } {
    let a = account($args);
    return a.$field;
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
