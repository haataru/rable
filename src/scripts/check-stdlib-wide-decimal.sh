#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="$(realpath "${1:-target/debug/rable}")"
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -R library/text library/outcome.rb library/wide_decimal.rb "$tmp/"
cp library/tests/{wide_probe,false_wide_overflow}.rb "$tmp/"
"$driver" verify library/wide_example.rb
"$driver" validate library/wide_example.rb
"$driver" build library/wide_example.rb -o "$tmp/example"
status=0
"$tmp/example" || status=$?
[[ "$status" == 255 ]]
if "$driver" verify "$tmp/false_wide_overflow.rb" >"$tmp/failure" 2>&1; then
    echo "accepted false overflowing decimal contract" >&2
    exit 1
fi
grep -Ei 'refuted|counterexample' "$tmp/failure"
for entry in parse_probe format_probe; do
    "$driver" build-scalar-object "$tmp/wide_probe.rb" --entry "$entry" -o "$tmp/$entry.o"
    cc -shared -Wl,-z,noexecstack "$tmp/$entry.o" -o "$tmp/$entry.so"
done
python3 library/tests/wide_oracle.py "$tmp"
