#!/usr/bin/env bash
# Real closed allocation-effect source -> admitted CFG -> static native ELF.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="$(realpath "${1:-target/debug/rable}")"
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
source=examples/owned-byte-buffer/main.rb
"$driver" verify "$source" --json | grep -q '"admitted":true'
"$driver" build "$source" -o "$tmp/program"
if readelf -l "$tmp/program" | grep -q INTERP; then echo unexpected_dynamic_interpreter >&2; exit 1; fi
status=0
"$tmp/program" || status=$?
[[ $status == 42 ]]
denied=0
prlimit --as=524288:524288 -- "$tmp/program" || denied=$?
[[ $denied == 0 ]]
status=0
"$driver" run "$source" || status=$?
[[ $status == 42 ]]
for bad in empty-read missing-cleanup; do
  src="compiler/rable-mir/tests/fixtures/byte-buffer/$bad.rb"
  if "$driver" verify "$src" --json > "$tmp/$bad.json"; then echo "unexpected admission: $bad" >&2; exit 1; fi
  grep -q '"admitted":false' "$tmp/$bad.json"
  if "$driver" build "$src" -o "$tmp/bad"; then echo "unexpected artifact: $bad" >&2; exit 1; fi
  [[ ! -e "$tmp/bad" ]]
done
# Never export an unrelated pure-MIR proof or overwrite an existing binary.
if "$driver" emit-mir "$source" -o "$tmp/not-pure.rmir"; then exit 1; fi
[[ ! -e "$tmp/not-pure.rmir" ]]
if "$driver" build "$source" -o "$tmp/program"; then exit 1; fi
status=0
"$tmp/program" || status=$?
[[ $status == 42 ]]
"$driver" validate "$source"
# Literal bounded ranges are admitted only after exact finite expansion.
loop=compiler/rable-mir/tests/fixtures/byte-buffer/bounded-push.rb
"$driver" verify "$loop" --json | grep -q '"admitted":true'
"$driver" build "$loop" -o "$tmp/loop"
status=0
"$tmp/loop" || status=$?
[[ $status == 42 ]]
denied=0
prlimit --as=524288:524288 -- "$tmp/loop" || denied=$?
[[ $denied == 0 ]]
"$driver" validate "$loop"
echo 'PASS actual allocation and denial, proof rejection, atomic artifact and decoded model'
