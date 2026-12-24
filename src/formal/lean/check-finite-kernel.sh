#!/usr/bin/env bash
# Original finite dependent proof terms checked independently in Lean and Rable.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../rable" && pwd)"
lean_bin="${LEAN:-lean}"
rable_bin="${RABLE:-$root/target/debug/rable}"

cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0 (see lean-toolchain)." >&2; exit 1
fi
if ! lean_output="$("$lean_bin" -DwarningAsError=true FiniteKernelModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2; exit 1
fi
printf '%s\n' "$lean_output"
expected=(
  Packet buildPacket consumePacket packetCount packetRoundTrip
  transportPacket packetTransportRefl
  unitEtaReverse unitWitness unitWitnessProjection Guard falseNotTrue
  falseTrueImpossiblePair emptyDependentPair
  flip flipInvolution repeatFlag repeatTwo repeatZero
  rawBoolPair rawEmptyPair rawUnitEta
)
expected_output="$(printf "'FiniteKernelModel.%s' does not depend on any axioms\n" "${expected[@]}")"
if [[ "$lean_output" != "$expected_output" ]]; then
    echo "Unexpected or missing axiom-free declaration report." >&2; exit 1
fi
if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean finite dependent kernel: 22 declarations checked; no axioms."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2; exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/finite-kernel
proof() {
    local file="$base/$1.rproof" output
    output="$("$rable_bin" prove "$file" 2>&1)" || { printf '%s\n' "$output" >&2; return 1; }
    printf '%s\n' "$output"
    [[ "$output" == "proved $file: $1" ]]
}
module() {
    local file="$base/$1.rmodule" name="$2" count="$3" output
    output="$("$rable_bin" prove-module "$file" 2>&1)" || { printf '%s\n' "$output" >&2; return 1; }
    printf '%s\n' "$output"
    [[ "$output" == "proved module $file: $name ($count declarations)" ]]
}
reject() {
    local command="$1" file="$2" expected="$3" output rc=0
    output="$("$rable_bin" "$command" "$file" 2>&1)" || rc=$?
    printf '%s\n' "$output"
    [[ "$rc" == 1 ]]
    grep -Fq "rable: $file:" <<< "$output"
    grep -Fq "$expected" <<< "$output"
    ! grep -Eq '^proved( module)? ' <<< "$output"
}
module indexed_packet indexedPacket 7
module unit_empty unitEmpty 7
module nat_bool natBool 5
proof raw_bool_pair
proof raw_empty_pair
proof raw_unit_eta
for name in discarded_branch fabricated_empty neutral_bool neutral_unit neutral_empty; do
    reject prove "$base/negative/$name.rproof" 'invalid proof term: type mismatch (not definitionally equal)'
done
reject prove "$base/negative/malformed.rproof" "expected term before ')'"
reject prove "$base/negative/universe.rproof" 'proof checking inconclusive: universe limit'
reject prove-module "$base/negative/wrong_transport.rmodule" 'declaration fabricated (kernel check): type mismatch'
reject prove-module "$base/negative/dead_definition.rmodule" 'declaration wrong (kernel check): type mismatch'

# A well-formed but too-deep finite term must be inconclusive rather than
# accepted or crash. The source is bounded and generated in a private temp dir.
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 - "$tmp/deep.rproof" <<'PY'
import sys
n=150
with open(sys.argv[1],"w",encoding="ascii") as f:
    f.write("(theorem deep nat " + "(succ "*n + "zero" + ")"*n + ")\n")
PY
reject prove "$tmp/deep.rproof" 'proof checking inconclusive:'
echo "Independent finite kernel check passed: 22 axiom-free Lean declarations, 22 accepted Rable declarations in six files, ten rejected or resource-limited files."
