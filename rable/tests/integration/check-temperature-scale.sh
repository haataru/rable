#!/usr/bin/env bash
# Exhaust the sensor input type and require refutation, not a syntax failure.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/temperature_scale_example.rb
"$driver" verify "$source"
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"
grep -F 'MIR and native exit agree: 42' "$tmp/model"
cp library/temperature_scale.rb library/tests/temperature_scale_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_scale_probe.rb" --entry sample -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/temperature_scale_cases.py "$tmp/probe.so"

cat > "$tmp/wrong.rb" <<'RB'
mod temperature_scale;
use crate::temperature_scale::fahrenheit_to_celsius;
#[verified]
#[total]
fn main() -> u64 {
    let v = fahrenheit_to_celsius(319);
    // 31.9 F -> -0.055... C, nearest tenth is -0.1 C, not zero.
    assert(v.tenths == 0);
    return 0;
}
RB
if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/refutation"; then
    echo 'accepted incorrect zero rounding' >&2; exit 1
fi
python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as file:
    report = json.load(file)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
    echo 'built incorrectly rounded example' >&2; exit 1
fi
[[ ! -e "$tmp/wrong" ]]
echo 'PASS: wrong negative rounding refuted; no ELF emitted'
