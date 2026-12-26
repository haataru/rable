#!/usr/bin/env bash
# The Python oracle generates observations. The state transition is native Rable.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

src=library/temperature_tracker_example.rb
"$driver" verify "$src"
"$driver" validate "$src" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 2, [0-9]+ instructions, bits 0x0000000000000002\)' "$tmp/model"
grep -F 'MIR and native exit agree: 2' "$tmp/model"

cp library/temperature_tracker.rb library/tests/temperature_tracker_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_tracker_probe.rb" --entry sample -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/temperature_tracker_cases.py "$tmp/probe.so"

for body in \
    'let s = start(20,80); let a = observe(s,81); assert(a.opened);' \
    'let s = start(20,80); let a = observe(s,0); let b = observe(a.next,0); let c = observe(b.next,0); assert(c.opened);' \
    'let s = start(20,80); let a = observe(s,81); let b = observe(a.next,80); assert(b.opened);' \
    'let s = start(20,80); let a = observe(s,81); let b = observe(a.next,92); let c = observe(b.next,19); assert(!c.closed);' \
    'let s = start(80,20);'; do
    cat > "$tmp/wrong.rb" <<RB
mod temperature_tracker;
use crate::temperature_tracker::start;
use crate::temperature_tracker::observe;
#[verified]
#[total]
fn main() -> u64 { $body return 0; }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/report"; then
        echo "accepted false tracker claim: $body" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built false tracker claim: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: rejected five false tracker claims; no ELF emitted'
