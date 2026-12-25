#!/usr/bin/env bash
# End-to-end contracts, native scalar ABI, and independent full-width oracle.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/intervals_example.rb
"$driver" verify "$source"
"$driver" build "$source" -o "$tmp/example"
code=0
"$tmp/example" || code=$?
[[ $code == 78 ]]
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 78, [0-9]+ instructions, bits 0x000000000000004e\)' "$tmp/model"
cp library/intervals.rb library/tests/interval_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/interval_probe.rb" --entry width -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/interval_cases.py "$tmp/probe.so"

for bad in touching reversed reversed_method; do
    if [[ $bad == touching ]]; then
        start=7; stop=10; expected=1; call="partition(a, b)"
    else
        start=10; stop=7; expected=0; call="partition(a, b)"
    fi
    if [[ $bad == reversed_method ]]; then call="a.partition(b)"; fi
    cat > "$tmp/$bad.rb" <<EOF
mod intervals;
use crate::intervals::partition;
use crate::intervals::Interval;
#[verified]
#[total]
fn main() -> u64 ensures { result == $expected } {
    let a:Interval = new Interval { start: 3, stop: 7 };
    let b:Interval = new Interval { start: $start, stop: $stop };
    let p = $call;
    return p.inside;
}
EOF
    if "$driver" verify "$tmp/$bad.rb" --json > "$tmp/refutation"; then
        echo "accepted invalid $bad example" >&2; exit 1
    fi
    python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    r = json.load(f)
assert not r["admitted"] and r["status"] == "refuted" and not r.get("diagnostics"), r
assert any(f["function"] == "main" and f["status"] == "refuted" for f in r["findings"]), r
PY
    if "$driver" build "$tmp/$bad.rb" -o "$tmp/unadmitted" > "$tmp/error" 2>&1; then
        echo "built invalid $bad example" >&2; exit 1
    fi
    [[ ! -e "$tmp/unadmitted" ]]
    echo "PASS: $bad refuted; no ELF emitted"
done
