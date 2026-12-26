#!/usr/bin/env bash
# Exact code-to-line and supplied parser-to-line native observations.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

src=library/temperature_line_report_example.rb
"$driver" verify "$src"
"$driver" validate "$src" > "$tmp/model" 2>&1 || { cat "$tmp/model" >&2; exit 1; }
grep -E 'MIR and decoded ELF model agree on full return \(exit 8, [0-9]+ instructions, bits 0x0000000000000008\)' "$tmp/model"
grep -F 'MIR and native exit agree: 8' "$tmp/model"

cp library/{temperature_report,temperature_line_report}.rb library/tests/temperature_line_report_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_line_report_probe.rb" --entry exercise -o "$tmp/code.o"
cc -shared -Wl,-z,noexecstack "$tmp/code.o" -o "$tmp/code.so"
"$driver" build-scalar-object "$src" --entry exercise_parsed -o "$tmp/parsed.o"
cc -shared -Wl,-z,noexecstack "$tmp/parsed.o" -o "$tmp/parsed.so"
python3 library/tests/temperature_line_report_cases.py "$tmp/code.so" "$tmp/parsed.so"

for body in \
    'let r = format_line_status(50001); assert(r.bytes[0] == 114);' \
    'let r = format_line_status(50002); assert(r.bytes[0] == 101);' \
    'let r = format_line_status(40004); assert(r.used == 6);' \
    'let r = format_line_status(2); assert(r.bytes[8] != 0);' \
    'let r = format_line_status(7); assert(r.known);'; do
    cat > "$tmp/wrong.rb" <<RB
mod temperature_report;
mod temperature_line_report;
use crate::temperature_line_report::format_line_status;
#[verified]
#[total]
fn main() -> u64 { $body return 0; }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/report"; then
        echo "accepted false line-report claim: $body" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built false line-report claim: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: rejected five false formatting claims; no ELF emitted'
