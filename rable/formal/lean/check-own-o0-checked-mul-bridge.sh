#!/usr/bin/env bash
# Independent Lean admission of actual retained proof-authorized checked multiply.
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
case_name='o0::width_validate::tests::exact_original_checked_mul_packets_data_for_lean_no_launch'
if ! cargo +1.100.1 test --locked -p rable-codegen --lib -- "$case_name" --exact --nocapture --test-threads=1 > "$work/rust.log" 2>&1; then
    cat "$work/rust.log"
    exit 1
fi
cat "$work/rust.log"
grep -Eq '^test result: ok\. 1 passed; 0 failed; 0 ignored;' "$work/rust.log"
awk -v dir="$work" '
    /^OWN_O0_CHECKED_MUL_BRIDGE_V1 / {
        width=$2
        sign=$3
        expected=((width==8 || width==16 || width==32 || width==64) && (sign==0 || sign==1) ? 28 : 0)
        key=width "-" sign
        if (!expected || NF != expected || seen[key]++) { bad=1; next }
        print > (dir "/actual-" key)
        n++
    }
    END { if (n != 8 || bad) exit 1 }
' "$work/rust.log"
cd "$here"
"$lean_bin" -DwarningAsError=true -o "$work/FixedBitwiseModel.olean" FixedBitwiseModel.lean >/dev/null
LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true -o "$work/OwnO0ShiftRefinement.olean" OwnO0ShiftRefinement.lean >/dev/null
if ! audit="$(LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true OwnO0CheckedMulRefinement.lean 2>&1)"; then
    printf '%s\n' "$audit"
    exit 1
fi
printf '%s\n' "$audit"
if ! printf '%s\n' "$audit" | awk '
    !/^.OwnO0CheckedMulRefinement\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 23) exit 1 }
'; then
    echo "Unexpected checked-IMUL Lean theorem report." >&2
    exit 1
fi
check_packet() {
    LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true --run OwnO0CheckedMulRefinement.lean "$1"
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
    grep -Fxq 'OWN_O0_CHECKED_MUL_REJECTED' <<< "$output"
}
# Exact 14-byte packet after a 14-field typed source binding.
# IMUL's low-word operation does not encode source signedness or width.
for width in 8 16 32 64; do
    for sign in 0 1; do
        actual="$work/actual-$width-$sign"
        accepted="$(check_packet "$actual")"
        printf '%s\n' "$accepted"
        grep -Fxq 'OWN_O0_CHECKED_MUL_ACCEPTED' <<< "$accepted"
        awk '{$17=192; print}' "$actual" > "$work/move_reg"
        awk '{$21=($21+8)%256; print}' "$actual" > "$work/scratch_bytes"
        awk '{$27=182; print}' "$actual" > "$work/opcode"
        awk '{$28=200; print}' "$actual" > "$work/dest"
        awk '{print $0 " 15 130 0 0 0 0"}' "$actual" > "$work/extra_branch"
        awk '{$5=$5+1; print}' "$actual" > "$work/finish_binding"
        awk '{$7=$7+1; print}' "$actual" > "$work/local_binding"
        awk '{$2=($2==8?16:8); print}' "$actual" > "$work/width_binding"
        awk '{$3=1-$3; print}' "$actual" > "$work/sign_binding"
        awk '{$13=0; print}' "$actual" > "$work/left_binding"
        awk '{$14=3; print}' "$actual" > "$work/right_binding"
        for mutation in move_reg scratch_bytes opcode dest extra_branch finish_binding local_binding width_binding sign_binding left_binding right_binding; do
            reject "$work/$mutation"
        done
        echo "Own O0 retained width=$width signed=$sign multiply packet admitted; eleven actual mutations rejected."
    done
done
echo "Own O0 eight signed/unsigned multiply packets admitted; 88 actual mutations rejected."
