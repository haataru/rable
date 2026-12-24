#!/usr/bin/env bash
# Exercise the source library with the actual Rable driver on x86-64 Linux.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="$(realpath "${1:-target/debug/rable}")"
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# This is also the downstream import test: installation consists only of
# copying source modules next to the consuming crate root.
cp -R library/text library/outcome.rb "$tmp/"
cp library/tests/*.rb "$tmp/"
for pair in decimal_example:255 utf8_example:10; do
    file="library/${pair%:*}.rb"
    expected=${pair#*:}
    "$driver" verify "$file"
    "$driver" validate "$file"
    "$driver" build "$file" -o "$tmp/${pair%:*}"
    status=0
    "$tmp/${pair%:*}" || status=$?
    [[ "$status" == "$expected" ]]
done
for bad in false_decimal false_utf8; do
    if "$driver" verify "$tmp/$bad.rb" >"$tmp/failure" 2>&1; then
        echo "accepted false contract: $bad" >&2
        exit 1
    fi
    # Guard against vacuous success from syntax, import, or solver errors.
    grep -Ei 'refuted|counterexample' "$tmp/failure"
done
for entry in decimal utf8; do
    "$driver" build-scalar-object "$tmp/probe.rb" --entry "$entry" -o "$tmp/$entry.o"
    cc -shared -Wl,-z,noexecstack "$tmp/$entry.o" -o "$tmp/$entry.so"
done
python3 library/tests/oracle.py "$tmp"
