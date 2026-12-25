#!/usr/bin/env bash
# Check the ordinary library and an independent modular-arithmetic oracle.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/counter_example.rb
"$driver" verify "$source"
"$driver" build "$source" -o "$tmp/example"
code=0
"$tmp/example" || code=$?
[[ $code == 15 ]]
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 15, [0-9]+ instructions, bits 0x000000000000000f\)' "$tmp/model"

cp library/counter.rb library/tests/counter_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/counter_probe.rb" --entry distance -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/counter_cases.py "$tmp/probe.so"

for bad in missed_wrap starting_out_of_range ending_out_of_range; do
    case "$bad" in
        missed_wrap) args='255, 0, 255'; claim='result == 0';;
        starting_out_of_range) args='256, 0, 255'; claim=true;;
        ending_out_of_range) args='0, 256, 255'; claim=true;;
    esac
    cat > "$tmp/$bad.rb" <<EOF
mod counter;
use crate::counter::ticks_since;
#[verified]
#[total]
fn main() -> u64 ensures { $claim } { return ticks_since($args); }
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
