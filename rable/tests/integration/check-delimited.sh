#!/usr/bin/env bash
# Check generic contracts at concrete capacities and compare native transitions.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/delimited_example.rb
"$driver" verify "$source"
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"
grep -F 'MIR and native exit agree: 42' "$tmp/model"

cp library/delimited.rb library/temperature_line_transport.rb library/tests/delimited_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/delimited_probe.rb" --entry exercise -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/delimited_cases.py "$tmp/probe.so"

for body in     'let s = empty::<const 0>([],44); let e = finish::<const 0>(feed::<const 0>(s,1)); assert(!e.ready); return 0;'     'let s = feed::<const 1>(empty::<const 1>([0],44),10); assert(s.ready); return 0;'     'let s = empty::<const 3>([0,0,0],44); let r = reset::<const 3>(s); return r.used;'; do
    cat > "$tmp/wrong.rb" <<RB
mod delimited;
use crate::delimited::empty;
use crate::delimited::feed;
use crate::delimited::finish;
use crate::delimited::reset;
#[verified]
#[total]
fn main() -> u64 { $body }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/refutation"; then
        echo "accepted invalid framing: $body" >&2; exit 1
    fi
    python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as file:
    report = json.load(file)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built invalid framing: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: discarded zero-capacity EOF, wrong delimiter and premature reset refuted'
