#!/usr/bin/env bash
# Nearest-rank contract, ordinary ELF, native scalar ABI and independent CDF oracle.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/quantiles_example.rb
"$driver" verify "$source"
"$driver" build "$source" -o "$tmp/example"
code=0
"$tmp/example" || code=$?
[[ $code == 95 ]]
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 95, [0-9]+ instructions, bits 0x000000000000005f\)' "$tmp/model"

cp library/{quantiles,sorted_values}.rb library/tests/quantiles_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/quantiles_probe.rb" --entry select_field -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/quantiles_cases.py "$tmp/probe.so"

for bad in empty zero_percent high_percent unsorted rounded_up; do
    used=2 percent=50 cells='10,20' claim='true'
    case "$bad" in
        empty) used=0 ;;
        zero_percent) percent=0 ;;
        high_percent) percent=101 ;;
        unsorted) cells='20,10' ;;
        rounded_up) claim='result == 20' ;;
    esac
    cat > "$tmp/$bad.rb" <<EOF
mod sorted_values;
mod quantiles;
use crate::sorted_values::SortedValues;
use crate::quantiles::nearest_rank;
#[verified]
#[total]
fn main() -> u64 ensures { $claim } {
    let q = new SortedValues<u64,const 2> { cells:[$cells], used:$used };
    let choice = nearest_rank::<u64,const 2>(q,$percent);
    return choice.value;
}
EOF
    if "$driver" verify "$tmp/$bad.rb" --json > "$tmp/verification"; then
        echo "accepted invalid $bad example" >&2; exit 1
    fi
    python3 - "$tmp/verification" <<'PY'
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
