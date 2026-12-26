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

cp library/word_counter.rb library/tests/word_counter_probe.rb "$tmp/"
for bits in 8 16 32 64; do
    "$driver" build-scalar-object "$tmp/word_counter_probe.rb" --entry "delta$bits" -o "$tmp/word$bits.o"
    cc -shared -Wl,-z,noexecstack "$tmp/word$bits.o" -o "$tmp/word$bits.so"
    python3 library/tests/counter_cases.py "$bits" "$tmp/word$bits.so"
done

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

# A register's period is its own word width. A wrong wider period is a
# contract refutation; a signed register is a distinct membership error.
for width in u8 i8; do
    cat > "$tmp/word_negative.rb" <<EOF
mod counter;
mod word_counter;
use crate::word_counter::elapsed;
#[verified]
#[total]
fn main() -> u64 ensures { result == 65411 } {
    let previous:$width=126;
    let current:$width=1;
    return elapsed(previous,current);
}
EOF
    if "$driver" verify "$tmp/word_negative.rb" --json > "$tmp/word_failure"; then
        echo "accepted invalid $width word counter" >&2; exit 1
    fi
    python3 - "$width" "$tmp/word_failure" <<'PY'
import json, sys
with open(sys.argv[2]) as f:
    r = json.load(f)
assert not r["admitted"], r
if sys.argv[1] == "u8":
    assert r["status"] == "refuted" and not r["diagnostics"], r
    assert any(f["function"] == "main" and f["status"] == "refuted" for f in r["findings"]), r
else:
    assert r["status"] == "error" and any(d["stage"] == "MIR" and "does not implement required trait bound" in d["message"] for d in r["diagnostics"]), r
PY
    if "$driver" build "$tmp/word_negative.rb" -o "$tmp/rejected" > "$tmp/error" 2>&1; then
        echo "built invalid $width word counter" >&2; exit 1
    fi
    [[ ! -e "$tmp/rejected" ]]
    echo "PASS: invalid $width register case rejected; no ELF emitted"
done
