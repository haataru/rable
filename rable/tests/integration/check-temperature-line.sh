#!/usr/bin/env bash
# Pure numeric line composition, independent native observations and fail-closed proof.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/temperature_line_example.rb
"$driver" validate "$source" > "$tmp/validate.log" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 4, [0-9]+ instructions, bits 0x0000000000000004\)' "$tmp/validate.log"
grep -F 'MIR and native exit agree: 4' "$tmp/validate.log"
"$driver" build-scalar-object "$source" --entry exercise -o "$tmp/line.o"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/temperature-line/hosted.c "$tmp/line.o" -o "$tmp/line"
"$tmp/line"

# An impossible success promise for an overlong line must not build.
cp library/{outcome,temperature_token,temperature_excursions,temperature_line_transport}.rb "$tmp/"
sed '/^pub fn parse_line(src:/a\    ensures { used <= 16 || is_variant(result,Result::<Batch,u8>::Ok) }' \
    library/temperature_line.rb > "$tmp/temperature_line.rb"
cp "$source" "$tmp/wrong.rb"
if "$driver" verify "$tmp/wrong.rb" --json > "$tmp/wrong.json"; then
    echo "accepted false overlong-line success claim" >&2
    exit 1
fi
python3 - "$tmp/wrong.json" <<'PY'
import json,sys
report=json.load(open(sys.argv[1]))
assert report["status"] == "refuted" and report["admitted"] is False, report
assert not report.get("diagnostics"), report
assert any(f["function"].endswith("_parse_line") and f["status"] == "refuted"
           for f in report["findings"]), report
PY
if "$driver" build "$tmp/wrong.rb" -o "$tmp/unadmitted"; then
    echo "emitted executable for false overlong-line claim" >&2
    exit 1
fi
test ! -e "$tmp/unadmitted"
