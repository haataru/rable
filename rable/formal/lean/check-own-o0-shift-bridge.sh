#!/usr/bin/env bash
# Independent Lean admission of the actual retained model-only u8 shift.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
lean_bin="${LEAN:-lean}"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0." >&2
    exit 1
fi
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cd "$root"
case_name='o0::width_validate::tests::exact_original_u8_shift_packet_data_for_lean_no_launch'
if ! cargo +1.100.1 test --locked -p rable-codegen --lib -- "$case_name" --exact --nocapture --test-threads=1 > "$work/rust.log" 2>&1; then
    cat "$work/rust.log"
    exit 1
fi
cat "$work/rust.log"
grep -Eq '^test result: ok\. 1 passed; 0 failed; 0 ignored;' "$work/rust.log"
awk '/^OWN_O0_SHIFT_BRIDGE_V1 / { if (NF != 46) bad=1; print; n++ } END { if (n != 1 || bad) exit 1 }' "$work/rust.log" > "$work/actual"
cd "$here"
"$lean_bin" -DwarningAsError=true -o "$work/FixedBitwiseModel.olean" FixedBitwiseModel.lean >/dev/null
LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true -o "$work/OwnO0ShiftRefinement.olean" OwnO0ShiftRefinement.lean >/dev/null
if ! audit="$(LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true OwnO0ShiftPacketCheck.lean 2>&1)"; then
    printf '%s\n' "$audit"
    exit 1
fi
printf '%s\n' "$audit"
if ! printf '%s\n' "$audit" | awk '
    !/^.OwnO0ShiftPacketCheck.accepted_record_refines. / { bad=1; next }
    /depends on axioms:/ {
        sub(/^.*depends on axioms: \[/, "")
        sub(/\]$/, "")
        n=split($0, items, /, */)
        for (i=1; i<=n; ++i)
            if (items[i]!="propext" && items[i]!="Classical.choice" && items[i]!="Quot.sound") bad=1
        ++count
        next
    }
    /does not depend on any axioms$/ { ++count; next }
    { bad=1 }
    END { if (bad || count != 1) exit 1 }
'; then
    echo "Unexpected Lean bridge theorem report." >&2
    exit 1
fi
check_packet() {
    LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true --run OwnO0ShiftPacketCheck.lean "$1"
}
accepted="$(check_packet "$work/actual")"
printf '%s\n' "$accepted"
grep -Fxq 'OWN_O0_SHIFT_BRIDGE_ACCEPTED' <<< "$accepted"
reject() {
    local output rc
    if output="$(check_packet "$1" 2>&1)"; then
        printf '%s\n' "$output"
        echo "Altered packet incorrectly admitted: $1" >&2
        exit 1
    else
        rc=$?
    fi
    printf '%s\n' "$output"
    [[ "$rc" -eq 1 ]]
    grep -Fxq 'OWN_O0_SHIFT_BRIDGE_REJECTED' <<< "$output"
}
# Mutation of the actual retained bytes and independently supplied binding.
awk '{$28=130; print}' "$work/actual" > "$work/guard_opcode"
awk '{$16=16; print}' "$work/actual" > "$work/count_bound"
awk '{$29=($29+1)%256; print}' "$work/actual" > "$work/branch_bytes"
awk '{$36=($36+8)%256; print}' "$work/actual" > "$work/scratch_bytes"
awk '{$42=232; print}' "$work/actual" > "$work/shift_opcode"
awk '{for(i=1;i<=42;i++) printf "%s%s",$i,(i==42?ORS:OFS)}' "$work/actual" > "$work/truncated"
awk '{$3=$3+1; print}' "$work/actual" > "$work/trap_binding"
awk '{$5=$5+1; print}' "$work/actual" > "$work/local_binding"
for mutation in guard_opcode count_bound branch_bytes scratch_bytes     shift_opcode truncated trap_binding local_binding; do
    reject "$work/$mutation"
done
echo "Own O0 actual retained shift packet admitted; eight actual byte/binding mutations rejected."
