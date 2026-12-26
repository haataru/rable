#!/usr/bin/env bash
# Pure signed ASCII numeric interpretation: exact proof and native observations.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/temperature_token_example.rb
"$driver" validate "$source" > "$tmp/validate.log" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 0, [0-9]+ instructions, bits 0xffffffffffff8000\)' "$tmp/validate.log"
grep -F 'MIR and native exit agree: 0' "$tmp/validate.log"
"$driver" validate library/temperature_token_batch_example.rb > "$tmp/batch.log" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 4, [0-9]+ instructions, bits 0x0000000000000004\)' "$tmp/batch.log"
grep -F 'MIR and native exit agree: 4' "$tmp/batch.log"
"$driver" build-scalar-object "$source" --entry exercise -o "$tmp/token.o"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/temperature-token/hosted.c "$tmp/token.o" -o "$tmp/token"
"$tmp/token"
cp library/{outcome,temperature_token}.rb "$tmp/"
sed 's/result == -32768/result == -32767/' "$source" > "$tmp/wrong.rb"
if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/wrong.json"; then
    echo "accepted false signed-decimal claim" >&2
    exit 1
fi
python3 - "$tmp/wrong.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "unknown" and report["admitted"] is False, report
assert not report.get("diagnostics"), report
assert any(f["function"] == "main" and f["status"] == "unknown" for f in report["findings"]), report
PY
if "$driver" build "$tmp/wrong.rb" -o "$tmp/unadmitted"; then
    echo "emitted executable for false signed-decimal claim" >&2
    exit 1
fi
test ! -e "$tmp/unadmitted"

# The whole-loop false claim above is inconclusive in the current verifier;
# separately refute a false *arithmetic* contract without induction.
sed 's/count != 1 || result == (cast::<i32>(src\[start\]) - 48)/count != 1 || result == (cast::<i32>(src[start]) - 48) + 1/' \
    library/temperature_token.rb > "$tmp/temperature_token.rb"
cp "$source" "$tmp/wrong-arithmetic.rb"
if "$driver" verify "$tmp/wrong-arithmetic.rb" --json > "$tmp/wrong-arithmetic.json"; then
    echo "accepted false magnitude relation" >&2
    exit 1
fi
python3 - "$tmp/wrong-arithmetic.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and report["admitted"] is False, report
assert not report.get("diagnostics"), report
assert any(f["function"].endswith("_magnitude") and f["status"] == "refuted"
           for f in report["findings"]), report
PY
if "$driver" build "$tmp/wrong-arithmetic.rb" -o "$tmp/unadmitted"; then
    echo "emitted executable for false magnitude relation" >&2
    exit 1
fi
test ! -e "$tmp/unadmitted"
