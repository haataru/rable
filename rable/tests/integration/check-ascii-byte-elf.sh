#!/usr/bin/env bash
# One admitted byte transform executable, many real inputs, independent oracle.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver=$(realpath "${1:-target/debug/rable}")
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
source=examples/ascii-byte-observation/main.rb

"$driver" verify "$source" --json > "$tmp/proof.json"
python3 - "$tmp/proof.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is True, report
PY
"$driver" build "$source" -o "$tmp/transform"
readelf -W -h "$tmp/transform" > "$tmp/header"
grep -Eq '^  Class:[[:space:]]+ELF64$' "$tmp/header"
grep -Eq '^  Type:[[:space:]]+EXEC' "$tmp/header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' "$tmp/header"
readelf -W -l "$tmp/transform" > "$tmp/segments"
if grep -q INTERP "$tmp/segments"; then
    echo "unexpected dynamic interpreter" >&2
    exit 1
fi
test -z "$(nm --format=posix --undefined-only "$tmp/transform")"
python3 tests/integration/ascii_byte_elf_oracle.py "$tmp/transform"

# Separate CLI validation: builds its own temporary artifact and compares
# decoded policies, proof/reference tuples, and actual controlled host cases.
"$driver" validate "$source" > "$tmp/validation" 2>&1 || {
    cat "$tmp/validation" >&2
    exit 1
}
grep -F 'Decoded 516 deterministic I/O policies matched the correlated proof/reference relation; 516 controlled native exit/output observations matched decoded policies' "$tmp/validation"
