#!/usr/bin/env bash
# Independent Lean exemplar checks paired with explicit Rable proof examples.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../rable" && pwd)"
lean_bin="${LEAN:-lean}"
rable_bin="${RABLE:-$root/target/debug/rable}"

cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0 (see lean-toolchain)." >&2
    exit 1
fi

if ! lean_output="$("$lean_bin" -DwarningAsError=true KernelModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
# Every one of these explicit terms must be entirely axiom-free. This includes
# rejecting sorryAx, standard Lean axioms, unexpected diagnostics and missing
# reports. The separate mathematical model has its own documented axiom policy.
if ! printf '%s\n' "$lean_output" | awk '
    /^.RableKernelModel\.[A-Za-z]+. does not depend on any axioms$/ { if (seen[$0]++) bad=1; ++count; next }
    { bad=1 }
    END { if (bad || count != 31) exit 1 }
'; then
    echo "Unexpected or missing Lean axiom-free report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only kernel comparison: 31 declarations checked, no axiom dependencies."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi
cd "$root"
check_proof() {
    local theorem="$1" lean_name="$2" file output
    file="examples/proofs/$theorem.rproof"
    echo "Statement correspondence: $theorem <-> RableKernelModel.$lean_name"
    if ! output="$("$rable_bin" prove "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        return 1
    fi
    printf '%s\n' "$output"
    grep -Fxq "proved $file: $theorem" <<< "$output"
}
check_rejected_proof() {
    local name="$1" expected="$2" file output
    file="examples/proofs/negative/$name.rproof"
    if output="$("$rable_bin" prove "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected proof acceptance: $file" >&2
        return 1
    fi
    printf '%s\n' "$output"
    grep -Fq "$expected" <<< "$output"
}
check_proof dependent_identity dependentIdentity
check_proof dependent_composition pointwiseComposition
check_proof indexed_reflexivity indexedReflexivity
check_proof dependent_transport dependentTransport
check_proof sigma_second sigmaProjectSecond
check_proof sigma_beta sigmaPairSecond
check_proof nat_add_zero addRightZero
check_proof nat_zero_add addLeftZero
check_proof beta_conversion betaSuccessor
check_rejected_proof wrong_refl 'type mismatch'
check_rejected_proof wrong_pair 'type mismatch'
check_rejected_proof type_in_type 'type mismatch'
check_rejected_proof free_variable 'unbound de Bruijn variable'
check_rejected_proof hole 'unknown atom'
echo "Independent dependent-kernel example cross-check passed: 31 axiom-free Lean declarations, 9 accepted and 5 rejected Rable proofs."
