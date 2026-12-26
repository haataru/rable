#!/usr/bin/env bash
# Pure compact encoding is native; the bounded line source is reference-only.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

src=library/temperature_line_compact_example.rb
"$driver" verify "$src"
"$driver" validate "$src" > "$tmp/model" 2>&1 || { cat "$tmp/model" >&2; exit 1; }
grep -E 'MIR and decoded ELF model agree on full return \(exit 67, [0-9]+ instructions, bits 0x0000000000000043\)' "$tmp/model"
grep -F 'MIR and native exit agree: 67' "$tmp/model"

cp library/temperature_line_compact.rb library/tests/temperature_line_compact_probe.rb "$tmp/"
"$driver" build-scalar-object "$tmp/temperature_line_compact_probe.rb" --entry exercise -o "$tmp/probe.o"
cc -shared -Wl,-z,noexecstack "$tmp/probe.o" -o "$tmp/probe.so"
python3 tests/integration/temperature_line_compact_cases.py native "$tmp/probe.so"

for body in \
    'assert(compact_line_status(40004) == 4);' \
    'assert(compact_line_status(50001) == compact_line_status(50002));' \
    'assert(compact_line_status(255) == 0);' \
    'assert(compact_line_status(7) == 7);'; do
    cat > "$tmp/wrong.rb" <<RB
mod temperature_line_compact;
use crate::temperature_line_compact::compact_line_status;
#[verified]
#[total]
fn main() -> u64 { $body return 0; }
RB
    if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/report"; then
        echo "accepted false compact-status claim: $body" >&2; exit 1
    fi
    python3 - "$tmp/report" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and not report["admitted"] and not report["diagnostics"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
    if "$driver" build "$tmp/wrong.rb" -o "$tmp/wrong" >/dev/null 2>&1; then
        echo "built false compact-status claim: $body" >&2; exit 1
    fi
    [[ ! -e "$tmp/wrong" ]]
done
echo 'PASS: four false encoding claims refuted; no ELF emitted'

"$driver" verify-line-stdio library/temperature_line_compact_stdio.rb --json > "$tmp/line-proof"
python3 - "$tmp/line-proof" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    r = json.load(f)
assert r["proof_verified"] is True and r["status"] == "verified", r
assert r["admitted"] is r["execution_supported"] is r["transport_verified"] is False, r
PY
python3 tests/integration/temperature_line_compact_cases.py reference "$driver"
