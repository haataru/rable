#!/usr/bin/env bash
# Independent Lean admission of actual retained unsigned 16/32/64 shifts.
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
case_name='o0::width_validate::tests::exact_original_wide_shift_packets_data_for_lean_no_launch'
if ! cargo +1.100.1 test --locked -p rable-codegen --lib -- "$case_name" --exact --nocapture --test-threads=1 > "$work/rust.log" 2>&1; then
    cat "$work/rust.log"
    exit 1
fi
cat "$work/rust.log"
grep -Eq '^test result: ok\. 1 passed; 0 failed; 0 ignored;' "$work/rust.log"
awk -v dir="$work" '
    /^OWN_O0_WIDE_SHIFT_BRIDGE_V1 / {
        width=$2
        expected=(width==16?47:(width==32?45:(width==64?43:0)))
        if (!expected || NF != expected || seen[width]++) { bad=1; next }
        print > (dir "/actual-" width)
        n++
    }
    END { if (n != 3 || bad) exit 1 }
' "$work/rust.log"
cd "$here"
"$lean_bin" -DwarningAsError=true -o "$work/FixedBitwiseModel.olean" FixedBitwiseModel.lean >/dev/null
LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true -o "$work/OwnO0ShiftRefinement.olean" OwnO0ShiftRefinement.lean >/dev/null
if ! audit="$(LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true OwnO0WideShiftRefinement.lean 2>&1)"; then
    printf '%s\n' "$audit"
    exit 1
fi
printf '%s\n' "$audit"
if ! printf '%s\n' "$audit" | awk '
    !/^.OwnO0WideShiftRefinement\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 8) exit 1 }
'; then
    echo "Unexpected wide-shift Lean theorem report." >&2
    exit 1
fi
check_packet() {
    LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true --run OwnO0WideShiftRefinement.lean "$1"
}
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
    grep -Fxq 'OWN_O0_WIDE_SHIFT_REJECTED' <<< "$output"
}
# For each width, independently mutate the actual retained bytes or binding.
for width in 16 32 64; do
    actual="$work/actual-$width"
    accepted="$(check_packet "$actual")"
    printf '%s\n' "$accepted"
    grep -Fxq 'OWN_O0_WIDE_SHIFT_ACCEPTED' <<< "$accepted"
    awk '{$29=130; print}' "$actual" > "$work/guard_opcode"
    awk '{$17=8; print}' "$actual" > "$work/count_bound"
    awk '{$30=($30+1)%256; print}' "$actual" > "$work/branch_bytes"
    awk '{$37=($37+8)%256; print}' "$actual" > "$work/scratch_bytes"
    awk '{$43=232; print}' "$actual" > "$work/shift_opcode"
    if [[ "$width" -eq 64 ]]; then
        awk '{print $0 " 144"}' "$actual" > "$work/suffix"
    else
        awk '{NF=NF-1; print}' "$actual" > "$work/suffix"
    fi
    awk '{$4=$4+1; print}' "$actual" > "$work/trap_binding"
    awk '{$6=$6+1; print}' "$actual" > "$work/local_binding"
    awk '{$2=($2==16?32:16); print}' "$actual" > "$work/width_binding"
    for mutation in guard_opcode count_bound branch_bytes scratch_bytes         shift_opcode suffix trap_binding local_binding width_binding; do
        reject "$work/$mutation"
    done
    echo "Own O0 retained u$width shift packet admitted; nine actual mutations rejected."
done
echo "Own O0 three additional unsigned shift packets admitted; 27 actual mutations rejected."
