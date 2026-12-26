#!/usr/bin/env bash
# Check the ordinary library and an independent arithmetic oracle.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/sizes_example.rb
"$driver" verify "$source"
"$driver" build "$source" -o "$tmp/example"
code=0
"$tmp/example" || code=$?
[[ $code == 42 ]]
"$driver" validate "$source" > "$tmp/model" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/model"

cp library/sizes.rb library/tests/sizes_probe.rb "$tmp/"
for field in units rounded fits; do
    "$driver" build-scalar-object "$tmp/sizes_probe.rb" --entry "$field" -o "$tmp/$field.o"
    cc -shared -Wl,-z,noexecstack "$tmp/$field.o" -o "$tmp/$field.so"
done
python3 library/tests/sizes_cases.py "$tmp/units.so" "$tmp/rounded.so" "$tmp/fits.so"

for bad in rounded_down overflow_wrapped zero_unit; do
    case "$bad" in
        rounded_down) args='10, 4'; claim='r.fits && r.bytes == 8';;
        overflow_wrapped) args='18446744073709551615, 2'; claim='r.fits';;
        zero_unit) args='0, 0'; claim=true;;
    esac
    cat > "$tmp/$bad.rb" <<EOF
mod sizes;
use crate::sizes::round_up;
#[verified]
#[total]
fn main() -> u64 { let r = round_up($args); assert($claim); return r.bytes; }
EOF
    if "$driver" verify "$tmp/$bad.rb" --json > "$tmp/refutation"; then
        echo "accepted invalid $bad example" >&2; exit 1
    fi
    python3 - "$tmp/refutation" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    r = json.load(f)
assert not r["admitted"] and r["status"] == "refuted" and not r["diagnostics"], r
assert any(f["function"] == "main" and f["status"] == "refuted" for f in r["findings"]), r
PY
    if "$driver" build "$tmp/$bad.rb" -o "$tmp/unadmitted" > "$tmp/error" 2>&1; then
        echo "built invalid $bad example" >&2; exit 1
    fi
    [[ ! -e "$tmp/unadmitted" ]]
    echo "PASS: $bad refuted; no ELF emitted"
done
