#!/usr/bin/env bash
# Real effectful source -> admitted CFG -> native static ELF.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/stdio-byte/main.rb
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
readelf -W -h "$tmp/program" > "$tmp/header"
grep -Eq '^  Class:[[:space:]]+ELF64$' "$tmp/header"
grep -Eq '^  Type:[[:space:]]+EXEC' "$tmp/header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' "$tmp/header"
readelf -W -l "$tmp/program" > "$tmp/segments"
if grep -q INTERP "$tmp/segments"; then
    echo "unexpected dynamic interpreter" >&2
    exit 1
fi
nm --format=posix --defined-only "$tmp/program" > "$tmp/symbols"
grep -Eq '^rable_io_read_byte T ' "$tmp/symbols"
grep -Eq '^rable_io_write_byte T ' "$tmp/symbols"
if grep -q '^rable_buffer_' "$tmp/symbols"; then
    echo "Io-only artifact linked the heap runtime" >&2
    exit 1
fi
test -z "$(nm --format=posix --undefined-only "$tmp/program")"
python3 examples/stdio-byte/observe.py "$tmp/program" "$driver" "$source"

for bad in eof write-failure; do
    src="examples/stdio-byte/negative/$bad.rb"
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

src=examples/stdio-byte/negative/missing-effect.rb
if "$driver" verify "$src" --json > "$tmp/missing.json" 2> "$tmp/missing.log"; then
    echo "accepted undeclared I/O" >&2
    exit 1
fi
# Depending on CLI routing this is effect-set admission or pure-MIR rejection.
# Require a semantic diagnostic rather than a missing file or parse error.
grep -Ei 'effect|io_read_byte' "$tmp/missing.json" "$tmp/missing.log"
if "$driver" build "$src" -o "$tmp/missing"; then
    echo "published undeclared I/O" >&2
    exit 1
fi
[[ ! -e "$tmp/missing" ]]
echo "PASS EOF/write-failure contracts refuted and undeclared I/O rejected; no artifacts."
