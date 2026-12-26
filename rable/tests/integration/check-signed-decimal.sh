#!/usr/bin/env bash
# The ABI probe is compiled once, then called for every signed i16 reading.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/signed_decimal_example.rb
"$driver" verify "$source"
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"
grep -F 'MIR and native exit agree: 42' "$tmp/model"
cp library/signed_decimal.rb library/tests/signed_decimal_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/signed_decimal_probe.rb" --entry sample -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/signed_decimal_cases.py "$tmp/probe.so"

for claim in 'v.bytes[0] == 48' 'v.used == 6'; do
    cat > "$tmp/wrong.rb" <<RB
mod signed_decimal;
use crate::signed_decimal::format_i16;
#[verified]
#[total]
fn main() -> u64 {
    let v = format_i16(-7);
    assert($claim);
    return 0;
}
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/refutation"; then
        echo "accepted incorrect signed format: $claim" >&2; exit 1
    fi
    python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as file:
    report = json.load(file)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built incorrect signed format: $claim" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: wrong sign and length claims refuted; no ELF emitted'
