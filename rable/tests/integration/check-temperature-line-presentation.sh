#!/usr/bin/env bash
# Pure classifier -> compact and human text with exact packed representation.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

src=library/temperature_line_presentation_example.rb
"$driver" verify "$src"
"$driver" validate "$src" > "$tmp/model" 2>&1 || { cat "$tmp/model" >&2; exit 1; }
grep -E 'MIR and decoded ELF model agree on full return \(exit 8, [0-9]+ instructions, bits 0x0000000000000008\)' "$tmp/model"
grep -F 'MIR and native exit agree: 8' "$tmp/model"

cp library/{outcome,temperature_token,temperature_line,temperature_line_transport,temperature_excursions,temperature_line_compact,temperature_line_classification,temperature_report,temperature_line_report,temperature_line_presentation}.rb library/tests/temperature_line_presentation_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_line_presentation_probe.rb" --entry exercise_completed -o "$tmp/completed.o"
cc -shared -Wl,-z,noexecstack "$tmp/completed.o" -o "$tmp/completed.so"
"$driver" build-scalar-object "$tmp/temperature_line_presentation_probe.rb" --entry exercise_compact -o "$tmp/compact.o"
cc -shared -Wl,-z,noexecstack "$tmp/compact.o" -o "$tmp/compact.so"
python3 tests/integration/temperature_line_presentation_cases.py "$tmp/completed.so" "$tmp/compact.so"

for body in \
    'let c = measurement_line_code(255,255,0,2); assert(c == 0);' \
    'let c = measurement_line_code(0,0,16,3); assert(c == 0);' \
    'let d = decode_compact_line_status(81); assert(d.code == 50001);' \
    'let d = decode_compact_line_status(7); assert(d.known);' \
    'let p = present_line_code(0); assert(p.lo == 99);'; do
    cat > "$tmp/wrong.rb" <<RB
mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod temperature_excursions;
mod temperature_line_compact;
mod temperature_line_classification;
mod temperature_report;
mod temperature_line_report;
mod temperature_line_presentation;
use crate::temperature_line_classification::measurement_line_code;
use crate::temperature_line_compact::decode_compact_line_status;
use crate::temperature_line_presentation::present_line_code;
#[verified]
#[total]
fn main() -> u64 { $body return 0; }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/report"; then
        echo "accepted false presentation claim: $body" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built false presentation claim: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: rejected five false presentation claims; no ELF emitted'
