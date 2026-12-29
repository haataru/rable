#!/usr/bin/env bash
# Independent Lean admission of actual retained proof-authorized unsigned checked subtracts.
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
case_name='o0::width_validate::tests::exact_original_unsigned_sub_packets_data_for_lean_no_launch'
if ! cargo +1.100.1 test --locked -p rable-codegen --lib -- "$case_name" --exact --nocapture --test-threads=1 > "$work/rust.log" 2>&1; then
    cat "$work/rust.log"
    exit 1
fi
cat "$work/rust.log"
grep -Eq '^test result: ok\. 1 passed; 0 failed; 0 ignored;' "$work/rust.log"
awk -v dir="$work" '
    /^OWN_O0_UNSIGNED_SUB_BRIDGE_V1 / {
        width=$2
        expected=((width==8 || width==16 || width==32 || width==64)?26:0)
        if (!expected || NF != expected || seen[width]++) { bad=1; next }
        print > (dir "/actual-" width)
        n++
    }
    END { if (n != 4 || bad) exit 1 }
' "$work/rust.log"
cd "$here"
"$lean_bin" -DwarningAsError=true -o "$work/FixedBitwiseModel.olean" FixedBitwiseModel.lean >/dev/null
LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true -o "$work/OwnO0ShiftRefinement.olean" OwnO0ShiftRefinement.lean >/dev/null
if ! audit="$(LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true OwnO0UnsignedSubRefinement.lean 2>&1)"; then
    printf '%s\n' "$audit"
    exit 1
fi
printf '%s\n' "$audit"
if ! printf '%s\n' "$audit" | awk '
    !/^.OwnO0UnsignedSubRefinement\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 12) exit 1 }
'; then
    echo "Unexpected unsigned-SUB Lean theorem report." >&2
    exit 1
fi
check_packet() {
    LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true --run OwnO0UnsignedSubRefinement.lean "$1"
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
    grep -Fxq 'OWN_O0_UNSIGNED_SUB_REJECTED' <<< "$output"
}
# Exact 13-byte packet after the 13-field source binding. SUB is
# width-independent: width is tied to the original fixture operands,
# checked by Rust and carried as bounded decimal source data.
for width in 8 16 32 64; do
    actual="$work/actual-$width"
    accepted="$(check_packet "$actual")"
    printf '%s\n' "$accepted"
    grep -Fxq 'OWN_O0_UNSIGNED_SUB_ACCEPTED' <<< "$accepted"
    awk '{$16=192; print}' "$actual" > "$work/move_reg"
    awk '{$20=($20+8)%256; print}' "$actual" > "$work/scratch_bytes"
    awk '{$25=1; print}' "$actual" > "$work/add_opcode"
    awk '{$26=193; print}' "$actual" > "$work/sub_dest"
    awk '{print $0 " 15 130 0 0 0 0"}' "$actual" > "$work/extra_branch"
    awk '{$4=$4+1; print}' "$actual" > "$work/finish_binding"
    awk '{$6=$6+1; print}' "$actual" > "$work/local_binding"
    awk '{$2=($2==8?16:8); print}' "$actual" > "$work/width_binding"
    awk '{$12=0; print}' "$actual" > "$work/left_binding"
    awk '{$13=2; print}' "$actual" > "$work/right_binding"
    for mutation in move_reg scratch_bytes add_opcode sub_dest extra_branch finish_binding local_binding width_binding left_binding right_binding; do
        reject "$work/$mutation"
    done
    echo "Own O0 retained u$width checked-sub packet admitted; ten actual mutations rejected."
done
echo "Own O0 four unsigned checked-sub packets admitted; 40 actual mutations rejected."
