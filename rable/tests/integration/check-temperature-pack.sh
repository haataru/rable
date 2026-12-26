#!/usr/bin/env bash
# Independent native codec oracle; the transport is pure Rable.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

src=library/temperature_pack_example.rb
"$driver" verify "$src"
"$driver" validate "$src" > "$tmp/model" 2>&1 || { cat "$tmp/model" >&2; exit 1; }
grep -E 'MIR and decoded ELF model agree on full return \(exit 2, [0-9]+ instructions, bits 0x0000000000000002\)' "$tmp/model"
grep -F 'MIR and native exit agree: 2' "$tmp/model"

overflow=library/temperature_pack_overlong_example.rb
"$driver" verify "$overflow"
"$driver" validate "$overflow" > "$tmp/overflow-model" 2>&1 || { cat "$tmp/overflow-model" >&2; exit 1; }
grep -E 'MIR and decoded ELF model agree on full return \(exit 4, [0-9]+ instructions, bits 0x0000000000000004\)' "$tmp/overflow-model"
grep -F 'MIR and native exit agree: 4' "$tmp/overflow-model"

cp library/temperature_line_transport.rb library/tests/temperature_pack_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_pack_probe.rb" --entry exercise -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 library/tests/temperature_pack_cases.py "$tmp/probe.so"

for body in \
    'let p = pack_line_prefix([1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],2); assert(p.lo == 258);' \
    'let p = pack_line_prefix([1,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0],1); assert(p.lo == 65281);' \
    'let p = pack_line_prefix([1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],17); assert(!p.too_long);' \
    'let p = pack_line_prefix([255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],17); assert(p.lo == 255);'; do
    cat > "$tmp/wrong.rb" <<RB
mod temperature_line_transport;
use crate::temperature_line_transport::pack_line_prefix;
#[verified]
#[total]
fn main() -> u64 { $body return 0; }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/report"; then
        echo "accepted false byte-prefix claim: $body" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built false byte-prefix claim: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: reversed-byte ordering, retained padding and both overflow claims refuted; no ELF emitted'
