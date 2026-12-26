#!/usr/bin/env bash
# Pure stateful transition on supplied completed observations; no host I/O.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
src=library/temperature_stream_step_example.rb
"$driver" verify "$src"
"$driver" validate "$src" > "$tmp/model" 2>&1 || { cat "$tmp/model" >&2; exit 1; }
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"
grep -F 'MIR and native exit agree: 42' "$tmp/model"

cp library/{outcome,temperature_token,temperature_line,temperature_line_transport,line_accumulator,temperature_line_event,temperature_tracker,temperature_batch_tracker,temperature_report,temperature_line_report,temperature_line_compact,temperature_line_presentation,temperature_stream_step}.rb library/tests/temperature_stream_step_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_stream_step_probe.rb" --entry exercise -o "$tmp/step.o"
cc -shared -Wl,-z,noexecstack "$tmp/step.o" -o "$tmp/step.so"
python3 tests/integration/temperature_stream_step_cases.py "$tmp/step.so"

# Universal terminal/report relations are real contracts, not only oracle cases.
# Parse success is not claimed for arbitrary bytes, nor is the whole stream
# determined by a host-level specification in this pure entry point.
for body in \
    'let s = new Tracker {low:20,high:80,streak:1}; let a = advance_line(s,0,0,16,3); assert(!a.stop);' \
    'let s = new Tracker {low:20,high:80,streak:-2}; let a = advance_line(s,0,0,0,2); assert(a.report.used > 0);' \
    'let s = new Tracker {low:20,high:80,streak:1}; let a = advance_line(s,0,0,2,4); assert(a.next.streak == 0);' \
    'let a = format_stream_status(8); assert(a.hi == 0x0000000a30206576);' \
    'let s = new Tracker {low:20,high:80,streak:0}; let r = classify_completed(s,0,0,0,2); assert(is_variant(r,Result::<Option<BatchTransition>,u8>::Err));'; do
    sed '/#\[verified\]/,$d' "$src" > "$tmp/wrong.rb"
    cat >> "$tmp/wrong.rb" <<RB
use crate::outcome::Option;
use crate::outcome::Result;
use crate::temperature_batch_tracker::BatchTransition;
use crate::temperature_stream_step::format_stream_status;
use crate::temperature_stream_step::classify_completed;
#[verified]
#[total]
fn main() -> u64 { $body return 0; }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/report"; then
        echo "accepted false stream-step claim: $body" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built false stream-step claim: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: rejected five false stream-step claims; no ELF emitted'
