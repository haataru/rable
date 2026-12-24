#!/usr/bin/env bash
# Independent Lean theorem checks and corresponding named module examples.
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

if ! lean_output="$("$lean_bin" -DwarningAsError=true NamedModuleModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"

# Require the exact expected report set, with no axioms or extra output.
expected=(
  Carrier genericId one throughId aliasReduces n chooseInner nearestBinder
  shadowDomain domainScope retainGlobal globalStaysClosed pack selectSecond
  sigmaReuse constFamily packet packetPayload packetProjection addRight rightZero
  leftZero two useInduction useRightZero zeroNotOne
)
expected_output="$(printf "'RableNamedModel.%s' does not depend on any axioms\n" "${expected[@]}")"
if [[ "$lean_output" != "$expected_output" ]]; then
    echo "Unexpected or missing axiom-free declaration report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only module correspondence: 26 checked declarations, no axiom dependencies."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi
cd "$root"
check_module() {
    local file="../src/formal/lean/fixtures/modules/$1.rmodule" name="$2" count="$3" output
    if ! output="$("$rable_bin" prove-module "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        return 1
    fi
    printf '%s\n' "$output"
    [[ "$output" == "proved module $file: $name ($count declarations)" ]]
}
check_rejected() {
    local file="../src/formal/lean/fixtures/modules/negative/$1.rmodule" expected="$2" output status
    if output="$("$rable_bin" prove-module "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected proof module acceptance: $file" >&2
        return 1
    else
        status=$?
    fi
    printf '%s\n' "$output"
    # Reject generic IO, unavailable CLI, panic, or resource errors. The
    # actual expected semantic/parser diagnostic must appear.
    [[ "$status" == 1 ]]
    grep -Fq "rable: $file: invalid proof term:" <<< "$output"
    grep -Fq "$expected" <<< "$output"
    if grep -Fq 'proved module ' <<< "$output"; then
        return 1
    fi
}
check_module transparency transparency 12
check_module dependent_pairs dependentPairs 7
check_module nat_induction inductionChain 6
check_rejected false_reuse 'declaration falseEquality (kernel check): type mismatch'
check_rejected forward_reference "unknown name 'later'"
check_rejected recursive_definition "unknown name 'self'"
check_rejected duplicate_global 'duplicate declaration repeat'
check_rejected escaped_binder "unknown name 'x'"
check_rejected reserved_global 'expected a valid non-reserved identifier'
echo "Independent named-module comparison passed: 26 axiom-free Lean declarations, 25 accepted declarations in 3 Rable modules, 6 rejected modules."
