#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

src=library/temperature_bank_example.rb
"$driver" verify "$src"
"$driver" validate "$src" > "$tmp/model" 2>&1 || { cat "$tmp/model" >&2; exit 1; }
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"
grep -F 'MIR and native exit agree: 42' "$tmp/model"

cp library/{outcome,bounded_map,temperature_tracker,temperature_bank}.rb library/tests/temperature_bank_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_bank_probe.rb" --entry exercise -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/temperature_bank_cases.py "$tmp/probe.so"

for body in \
    'let s = new_bank::<const 1>(20,80,[0],[0]); let a = record::<const 1>(s,12,81); assert(a.found);' \
    'let s = new_bank::<const 1>(20,80,[0],[0]); let a = register::<const 1>(s,11); let b = record::<const 1>(a.state,11,81); let c = register::<const 1>(b.state,11); assert(c.state.states.values[0] == 0);' \
    'let s = new_bank::<const 1>(20,80,[0],[0]); let a = register::<const 1>(s,11); let b = register::<const 1>(a.state,12); assert(b.status == REGISTERED);' \
    'let s = new_bank::<const 2>(20,80,[0,0],[0,0]); let a = register::<const 2>(s,11); let b = register::<const 2>(a.state,12); let c = record::<const 2>(b.state,11,81); assert(c.state.states.values[1] == 1);'; do
    cat > "$tmp/wrong.rb" <<RB
mod outcome;
mod bounded_map;
mod temperature_tracker;
mod temperature_bank;
use crate::temperature_bank::new_bank;
use crate::temperature_bank::register;
use crate::temperature_bank::record;
use crate::temperature_bank::REGISTERED;
#[verified]
#[total]
fn main() -> u64 { $body return 0; }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/report"; then
        echo "accepted false sensor-bank claim: $body" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built false sensor-bank claim: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: rejected four false sensor-bank claims; no ELF emitted'
