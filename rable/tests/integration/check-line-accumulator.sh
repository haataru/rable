#!/usr/bin/env bash
# Verify local transitions, ordinary composition and a native finite-input oracle.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

for case in 'example:42:2a' 'measurement_example:2:02' 'overlong_example:4:04'; do
    IFS=: read -r name expected bits <<< "$case"
    source="library/line_accumulator_${name}.rb"
    "$driver" verify "$source"
    "$driver" validate "$source" > "$tmp/model" 2>&1
    grep -E "MIR and decoded ELF model agree on full return \(exit $expected, [0-9]+ instructions, bits 0x00000000000000$bits\)" "$tmp/model"
    grep -F "MIR and native exit agree: $expected" "$tmp/model"
done

cp library/line_accumulator.rb library/temperature_line_transport.rb library/tests/line_accumulator_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/line_accumulator_probe.rb" --entry exercise -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/line_accumulator_cases.py "$tmp/probe.so"

for body in     'let s = feed(empty_line(),10); let t = feed(s,55); return t.used;'     'let s = finish(empty_line()); assert(s.ready); return 0;'     'let s = feed(feed(empty_line(),55),10); assert(s.bytes[0] == 0); return 0;'; do
    cat > "$tmp/wrong.rb" <<RB
mod line_accumulator;
use crate::line_accumulator::empty_line;
use crate::line_accumulator::feed;
use crate::line_accumulator::finish;
#[verified]
#[total]
fn main() -> u64 { $body }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/refutation"; then
        echo "accepted invalid line behavior: $body" >&2; exit 1
    fi
    python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as file:
    report = json.load(file)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built invalid line behavior: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: lost event, empty EOF and discarded prefix claims refuted; no ELF emitted'
