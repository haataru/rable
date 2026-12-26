#!/usr/bin/env bash
# Test the public query through the ordinary compiler, ELF and scalar ABI.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/range_query_example.rb
"$driver" verify "$source"
"$driver" build "$source" -o "$tmp/example"
code=0
"$tmp/example" || code=$?
[[ $code == 234 ]]
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 234, [0-9]+ instructions, bits 0x00000000000000ea\)' "$tmp/model"

cp library/{outcome,range_query,sorted_values}.rb library/tests/range_query_probe.rb "$tmp/"
for kind in signed unsigned; do
    "$driver" build-scalar-object "$tmp/range_query_probe.rb" --entry "inspect_$kind" -o "$tmp/$kind.o"
    cc -shared -Wl,-z,noexecstack "$tmp/$kind.o" -o "$tmp/$kind.so"
done
python3 library/tests/range_query_cases.py "$tmp/signed.so" "$tmp/unsigned.so"

for bad in reversed empty count exclusive unsorted inactive; do
    cells='1,2' low=1 high=2
    case "$bad" in
        reversed) low=3; check='is_variant(x,Option::<CountedRange>::Some)' ;;
        empty) low=3; high=4; check='is_variant(x,Option::<CountedRange>::None)' ;;
        count) check='payload(x,Option::<CountedRange>::Some,0).count == 1' ;;
        exclusive) check='payload(x,Option::<CountedRange>::Some,0).past == 1' ;;
        unsorted) cells='2,1'; check='true' ;;
        inactive) low=3; check='payload(x,Option::<CountedRange>::Some,0).count == 0' ;;
    esac
    cat > "$tmp/$bad.rb" <<EOF
mod outcome;
mod sorted_values;
mod range_query;
use crate::outcome::Option;
use crate::range_query::count_closed;
use crate::sorted_values::CountedRange;
use crate::sorted_values::SortedValues;
#[verified]
#[total]
fn main() -> u64 {
    let q = new SortedValues<u64,const 2> { cells:[$cells], used:2 };
    let x = count_closed::<u64,const 2>(q,$low,$high);
    assert($check);
    return 0;
}
EOF
    if "$driver" verify "$tmp/$bad.rb" --json > "$tmp/result"; then
        echo "accepted invalid $bad example" >&2; exit 1
    fi
    python3 - "$tmp/result" "$bad" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    r = json.load(f)
assert not r["admitted"] and not r.get("diagnostics"), r
main = [v for v in r["findings"] if v["function"] == "main"]
if sys.argv[2] == "inactive":
    # Projecting a field from None is undefined, not an ordinary false equality.
    assert r["status"] in ("unknown", "refuted") and any(
        v["status"] == r["status"] and "definedness" in v["obligation"] for v in main
    ), r
else:
    assert r["status"] == "refuted" and any(v["status"] == "refuted" for v in main), r
PY
    if "$driver" build "$tmp/$bad.rb" -o "$tmp/unadmitted" > "$tmp/error" 2>&1; then
        echo "built invalid $bad example" >&2; exit 1
    fi
    [[ ! -e "$tmp/unadmitted" ]]
    echo "PASS: $bad rejected; no ELF emitted"
done
