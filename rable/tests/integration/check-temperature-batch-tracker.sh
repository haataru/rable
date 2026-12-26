#!/usr/bin/env bash
# Transactional bounded batch tracker over supplied parsed values and lines.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

src=library/temperature_batch_tracker_example.rb
"$driver" verify "$src"
"$driver" validate "$src" > "$tmp/model" 2>&1 || { cat "$tmp/model" >&2; exit 1; }
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"
grep -F 'MIR and native exit agree: 42' "$tmp/model"

cp library/{outcome,temperature_token,temperature_line,temperature_line_transport,line_accumulator,temperature_line_event,temperature_tracker,temperature_batch_tracker}.rb library/tests/temperature_batch_tracker_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_batch_tracker_probe.rb" --entry exercise_decoded -o "$tmp/decoded.o"
cc -shared -Wl,-z,noexecstack "$tmp/decoded.o" -o "$tmp/decoded.so"
"$driver" build-scalar-object "$tmp/temperature_batch_tracker_probe.rb" --entry exercise_completed -o "$tmp/completed.o"
cc -shared -Wl,-z,noexecstack "$tmp/completed.o" -o "$tmp/completed.so"
python3 tests/integration/temperature_batch_tracker_cases.py "$tmp/decoded.so" "$tmp/completed.so"

for body in \
    'let s = new Tracker {low:20,high:80,streak:1}; let a = apply_batch(s,[92,0,0,0],1); assert(!a.opened);' \
    'let s = new Tracker {low:20,high:80,streak:2}; let a = apply_batch(s,[92,0,0,0],1); assert(a.opened);' \
    'let s = new Tracker {low:20,high:80,streak:1}; let a = apply_batch(s,[92,100,0,0],4); assert(a.first == 3);' \
    'let s = new Tracker {low:20,high:80,streak:-2}; let r = apply_decoded(s,Result::<Batch,u8>::Err(1)); assert(payload(r,Result::<BatchTransition,RejectedBatch>::Err,0).next.streak == 0);'; do
    cat > "$tmp/wrong.rb" <<RB
mod outcome;
mod temperature_token;
mod temperature_line;
mod line_accumulator;
mod temperature_line_event;
mod temperature_tracker;
mod temperature_batch_tracker;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_tracker::Tracker;
use crate::temperature_batch_tracker::BatchTransition;
use crate::temperature_batch_tracker::RejectedBatch;
use crate::temperature_batch_tracker::apply_batch;
use crate::temperature_batch_tracker::apply_decoded;
#[verified]
#[total]
fn main() -> u64 { $body return 0; }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/report"; then
        echo "accepted false batch-tracker claim: $body" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built false batch-tracker claim: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: rejected four false batch-tracker claims; no ELF emitted'
