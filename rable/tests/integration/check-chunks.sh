#!/usr/bin/env bash
# Verify exact chunk cover contracts, emitted code and rejection at the CLI.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/chunks_example.rb
"$driver" verify "$source"
"$driver" build "$source" -o "$tmp/example"
code=0
"$tmp/example" || code=$?
[[ $code == 42 ]]
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"

cp library/{chunks,intervals,sizes}.rb library/tests/chunks_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/chunks_probe.rb" --entry field -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/chunks_cases.py "$tmp/probe.so"

for bad in contact exact past_max zero_unit reversed; do
    case "$bad" in
      contact)  a=1; b=16; c=16; d=17; unit=4; claim='s.count == 1';;
      exact)    a=1; b=17; c=1; d=16; unit=4; claim='s.past == 5';;
      past_max) a=18446744073709551614; b=18446744073709551615; c=$a; d=$b; unit=2; claim='s.past == 0';;
      zero_unit) a=0; b=0; c=0; d=0; unit=0; claim=true;;
      reversed) a=2; b=1; c=1; d=1; unit=1; claim=true;;
    esac
    cat > "$tmp/$bad.rb" <<EOF
mod intervals;
mod sizes;
mod chunks;
use crate::intervals::Interval;
use crate::chunks::cover;
#[verified]
#[total]
fn main() -> u64 {
    let domain = new Interval { start:$a, stop:$b };
    let requested = new Interval { start:$c, stop:$d };
    let s = cover(domain,requested,$unit);
    assert($claim);
    return s.count;
}
EOF
    if "$driver" verify "$tmp/$bad.rb" --json > "$tmp/report"; then
        echo "accepted invalid $bad example" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    r = json.load(f)
assert not r["admitted"] and r["status"] == "refuted" and not r["diagnostics"], r
assert any(f["function"] == "main" and f["status"] == "refuted" for f in r["findings"]), r
PY
    if "$driver" build "$tmp/$bad.rb" -o "$tmp/$bad" > "$tmp/error" 2>&1; then
        echo "built invalid $bad example" >&2; exit 1
    fi
    [[ ! -e "$tmp/$bad" ]]
    echo "PASS: $bad refuted; no ELF emitted"
done
