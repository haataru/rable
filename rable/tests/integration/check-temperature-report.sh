#!/usr/bin/env bash
# Verify ordinary composition and inspect every report byte through the scalar ABI.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/temperature_report_example.rb
"$driver" verify "$source"
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"
grep -F 'MIR and native exit agree: 42' "$tmp/model"

cp library/temperature_report.rb library/tests/temperature_report_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_report_probe.rb" --entry sample -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/temperature_report_cases.py "$tmp/probe.so"

for body in     'let line = format_status(9); return line.used;'     'let line = format_status(4); assert(line.bytes[6] == 50); return 0;'     'let line = format_status(0); assert(line.bytes[6] == 48); return 0;'; do
    cat > "$tmp/wrong.rb" <<RB
mod temperature_report;
use crate::temperature_report::format_status;
#[verified]
#[total]
fn main() -> u64 { $body }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/refutation"; then
        echo "accepted invalid report: $body" >&2; exit 1
    fi
    python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as file:
    report = json.load(file)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built invalid report: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: invalid status, wrong index, and wrong padding refuted; no ELF emitted'
