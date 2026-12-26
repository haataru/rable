#!/usr/bin/env bash
# The Python adapter specializes ordinary numeric inputs; it is not native stdin.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

file=library/temperature_excursions_example.rb
"$driver" verify "$file" --json > "$tmp/proof.json"
python3 - "$tmp/proof.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as src:
    report = json.load(src)
assert report["admitted"] is True and report["status"] == "verified", report
assert not report.get("diagnostics"), report
assert all(f["status"] == "proved" for f in report["findings"]), report
required = {
    "main",
    "__rable_module_22_temperature_excursions_15_first_excursion",
    "__rable_module_22_temperature_excursions_12_check_header",
    "__rable_module_22_temperature_excursions_6_assess",
    "__rable_module_22_temperature_excursions_6_status",
}
assert required <= {f["function"] for f in report["findings"]}, report
PY
"$driver" validate "$file" > "$tmp/validate.log" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 4, [0-9]+ instructions, bits 0x0000000000000004\)' "$tmp/validate.log"
grep -F 'MIR and native exit agree: 4' "$tmp/validate.log"
"$driver" validate library/temperature_header_example.rb > "$tmp/header.log" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 14, [0-9]+ instructions, bits 0x000000000000000e\)' "$tmp/header.log"
grep -F 'MIR and native exit agree: 14' "$tmp/header.log"

# A caller cannot claim reversed-band precedence when both inputs are bad.
cp library/{outcome,temperature_excursions}.rb "$tmp/"
cat > "$tmp/wrong.rb" <<'RB'
mod outcome;
mod temperature_excursions;
use crate::temperature_excursions::HeaderCheck;
use crate::temperature_excursions::check_header;
#[verified]
#[total]
fn main() -> bool ensures { result } {
    let checked = check_header(5,80,20);
    return is_variant(checked,HeaderCheck::InvertedLimits);
}
RB
if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/wrong.json"; then
    echo 'wrong error precedence unexpectedly verified' >&2
    exit 1
fi
python3 - "$tmp/wrong.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as src:
    report = json.load(src)
assert report["status"] == "refuted" and not report["admitted"], report
assert any(f["function"] == "main" and f["status"] == "refuted" for f in report["findings"]), report
PY
if "$driver" build "$tmp/wrong.rb" -o "$tmp/rejected" > "$tmp/build.log" 2>&1 || [[ -e "$tmp/rejected" ]]; then
    echo 'wrong error precedence produced or admitted an executable' >&2
    exit 1
fi
python3 tools/temperature_batch.py --rable "$driver" --self-test

# Unlike the Python specialization baseline above, this native C/Rable client
# is linked once. Neither the compiler nor Python is invoked by its process.
"$driver" build-scalar-object library/temperature_batch_entry.rb --entry batch_status -o "$tmp/status.o"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/temperature-batch/host.c "$tmp/status.o" -o "$tmp/temperature-batch"
python3 tests/integration/temperature_batch_host.py "$tmp/temperature-batch"
