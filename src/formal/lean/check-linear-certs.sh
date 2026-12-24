#!/usr/bin/env bash
# Independent Lean certificate principles plus concrete Rable CLI admission.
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

if ! lean_output="$("$lean_bin" -DwarningAsError=true LinearCertificateModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"

# Lean's documented standard basis is allowed here; no arbitrary axioms,
# missing reports, placeholder proofs, duplicated labels or extra diagnostics.
expected=(
  dot_add dot_scale dot_zero sumLhs_coeff weighted_inequality weighted_contradiction
  branch_contradiction int_strict int_complement_le int_complement_lt
  int_equality int_disequality int_disequality_disjoint bool_true bool_false
  concrete_weighted concrete_dnf bounded_increment bounded_narrow
  guarded_disjunction false_contract_witness
)
mapfile -t reports <<< "$lean_output"
if [[ "${#reports[@]}" != "${#expected[@]}" ]]; then
    echo "Unexpected number of axiom reports." >&2
    exit 1
fi
for i in "${!expected[@]}"; do
    suffix="${reports[i]#"'RableLinearModel.${expected[i]}' "}"
    if [[ "$suffix" == "does not depend on any axioms" ]]; then
        continue
    fi
    if [[ "$suffix" != depends\ on\ axioms:\ \[*\] ]]; then
        echo "Unexpected Lean report: ${reports[i]}" >&2
        exit 1
    fi
    suffix="${suffix#depends on axioms: [}"
    suffix="${suffix%]}"
    IFS=',' read -r -a items <<< "$suffix"
    for axiom in "${items[@]}"; do
        axiom="${axiom# }"
        case "$axiom" in
            propext|Quot.sound|Classical.choice) ;;
            *) echo "Unexpected Lean axiom: $axiom" >&2; exit 1 ;;
        esac
    done
done
if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only linear comparison: 21 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi
cd "$root"
check_admitted() {
    local file="../src/formal/lean/fixtures/linear/$1.rb" count="$2" total="$3" output
    if ! output="$("$rable_bin" certify-linear "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        return 1
    fi
    printf '%s\n' "$output"
    [[ "$output" == "certified linear $file: $count UNSAT query certificate(s) / $total total solver queries" ]]
}
check_rejected() {
    local file="../src/formal/lean/fixtures/linear/negative/$1.rb" reason="$2" detail="$3" output status
    if output="$("$rable_bin" certify-linear "$file" 2>&1)"; then
        printf '%s\n' "$output" >&2
        echo "Unexpected linear certificate admission." >&2
        return 1
    else
        status=$?
    fi
    printf '%s\n' "$output"
    [[ "$status" == 1 ]]
    grep -Fq "rable: $file: $reason" <<< "$output"
    grep -Fq "$detail" <<< "$output"
}
check_admitted bounded_increment 3 4
check_admitted guarded_narrow 2 3
check_admitted disjunction 1 2
check_rejected false_contract 'no linear certificate:' 'Refuted: ensures[1]'
# The following are individually verified ordinary programs, but their
# obligations exceed the independently certified arithmetic fragment.
"$rable_bin" verify ../src/formal/lean/fixtures/linear/negative/nonlinear.rb
check_rejected nonlinear 'unsupported linear formula:' 'nonlinear multiplication'
"$rable_bin" verify ../src/formal/lean/fixtures/linear/negative/division.rb
check_rejected division 'unsupported linear formula:' 'unsupported assertion operator'
echo "Independent linear comparison passed: 21 Lean theorems, 6 certified UNSAT queries across 3 Rable fixtures, 3 rejected certificate requests."
