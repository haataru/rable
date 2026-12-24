#!/usr/bin/env bash
# End-to-end mixed allocation and single-byte standard I/O acceptance.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/workspace-command/main.rb
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

"$driver" verify "$source" --json > "$tmp/verify.json"
python3 - "$tmp/verify.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is True, report
PY
"$driver" build "$source" -o "$tmp/program"
readelf -W -l "$tmp/program" > "$tmp/segments"
if grep -q INTERP "$tmp/segments"; then
    echo "unexpected dynamic interpreter" >&2
    exit 1
fi
readelf -W -h "$tmp/program" > "$tmp/header"
grep -Eq '^  Class:[[:space:]]+ELF64$' "$tmp/header"
grep -Eq '^  Type:[[:space:]]+EXEC' "$tmp/header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' "$tmp/header"
nm --format=posix --defined-only "$tmp/program" > "$tmp/symbols"
for symbol in rable_io_read_byte rable_io_write_byte rable_buffer_new rable_buffer_grow rable_buffer_push rable_buffer_read rable_buffer_release; do
    grep -Eq "^$symbol T " "$tmp/symbols"
done
test -z "$(nm --format=posix --undefined-only "$tmp/program")"
python3 examples/workspace-command/observe.py "$tmp/program"

# Preserve one canonical example and generate two semantically near-miss
# variants to avoid duplicate source drifting away from the working program.
sed 's/ || result == 5//' "$source" > "$tmp/deny-is-impossible.rb"
sed 's/vec_try_push(\&mut workspace, 89)/vec_try_push(\&mut workspace, 88)/' "$source" > "$tmp/wrong-ack.rb"
for bad in deny-is-impossible wrong-ack; do
    src="$tmp/$bad.rb"
    if "$driver" verify "$src" --json > "$tmp/$bad.json"; then
        echo "accepted false contract: $bad" >&2
        exit 1
    fi
    python3 - "$tmp/$bad.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is False, report
assert report["status"] == "refuted", report
PY
    if "$driver" build "$src" -o "$tmp/$bad"; then
        echo "published false contract: $bad" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$bad" ]]
done
echo "PASS allocation denial and corrupt stored acknowledgement both refuted when excluded."
