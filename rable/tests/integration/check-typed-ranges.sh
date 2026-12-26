#!/usr/bin/env bash
# Typed ordinary range iteration: proof, independent native oracle, and model.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=examples/typed_ranges.rb
"$driver" validate "$source" > "$tmp/validate.log" 2>&1
grep -E 'MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)' "$tmp/validate.log"
grep -F 'MIR and native exit agree: 42' "$tmp/validate.log"

"$driver" build-scalar-object "$source" --entry count_i8 -o "$tmp/count.o"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/typed_ranges_host.c "$tmp/count.o" -o "$tmp/count"
"$tmp/count"

# A false user invariant is still a proof obligation at the ordered header.
cat > "$tmp/false-invariant.rb" <<'RABLE'
#[verified] #[total]
fn main() -> u8 {
    for i:i8 in -2..1 invariant { i >= 0 } {}
    return 0;
}
RABLE
if "$driver" verify "$tmp/false-invariant.rb" --json > "$tmp/false.json"; then
    echo "accepted false signed range invariant" >&2
    exit 1
fi
python3 - "$tmp/false.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["status"] == "refuted" and report["admitted"] is False, report
assert not report.get("diagnostics"), report
PY
if "$driver" build "$tmp/false-invariant.rb" -o "$tmp/unadmitted"; then
    echo "emitted executable for false signed range invariant" >&2
    exit 1
fi
test ! -e "$tmp/unadmitted"
