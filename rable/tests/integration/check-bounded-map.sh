#!/usr/bin/env bash
# Verify ordinary bounded maps and compare real native map operations.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/bounded_map_example.rb
"$driver" verify "$source"
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"
grep -F 'MIR and native exit agree: 42' "$tmp/model"

cp library/bounded_map.rb library/outcome.rb library/tests/bounded_map_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/bounded_map_probe.rb" --entry exercise -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/bounded_map_cases.py "$tmp/probe.so"

for body in     'let s = empty::<i16,const 1>([0],[0]); let r = put::<i16,const 1>(s,7,9); let f = put::<i16,const 1>(r.state,8,7); assert(f.accepted); return 0;'     'let s = empty::<i16,const 1>([0],[0]); let r = put::<i16,const 1>(s,7,9); let f = put::<i16,const 1>(r.state,7,4); assert(!f.accepted); return 0;'     'let m = new BoundedMap<i16,const 2>{keys:[1,1],values:[2,3],used:2}; let r = find::<i16,const 2>(m,1); return r;'     'let m = empty::<i16,const 1>([0],[0]); let p = put::<i16,const 1>(m,5,7); let r = remove::<i16,const 1>(p.state,5,-1); assert(r.state.used == 1); return 0;'; do
    cat > "$tmp/wrong.rb" <<RB
mod outcome;
mod bounded_map;
use crate::bounded_map::BoundedMap;
use crate::bounded_map::empty;
use crate::bounded_map::find;
use crate::bounded_map::put;
use crate::bounded_map::remove;
#[verified]
#[total]
fn main() -> u64 { $body }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/refutation"; then
        echo "accepted invalid map: $body" >&2; exit 1
    fi
    python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as file:
    report = json.load(file)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built invalid map: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: full insertion, full replacement, duplicate keys and removal claims refuted'
