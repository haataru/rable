#!/usr/bin/env bash
# Independent Lean admission of actual retained signed finite-width left shifts.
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
case_name='o0::width_validate::tests::exact_original_signed_shl_packets_data_for_lean_no_launch'
if ! cargo +1.100.1 test --locked -p rable-codegen --lib -- "$case_name" --exact --nocapture --test-threads=1 > "$work/rust.log" 2>&1; then
    cat "$work/rust.log"
    exit 1
fi
cat "$work/rust.log"
grep -Eq '^test result: ok\. 1 passed; 0 failed; 0 ignored;' "$work/rust.log"
awk -v dir="$work" '
    /^OWN_O0_SIGNED_SHL_BRIDGE_V1 / {
        width=$2
        expected=(width==8 || width==16 ? 47 : (width==32 ? 46 : (width==64 ? 43 : 0)))
        if (!expected || NF != expected || seen[width]++) { bad=1; next }
        print > (dir "/actual-" width)
        n++
    }
    END { if (n != 4 || bad) exit 1 }
' "$work/rust.log"
cd "$here"
"$lean_bin" -DwarningAsError=true -o "$work/FixedBitwiseModel.olean" FixedBitwiseModel.lean >/dev/null
LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true -o "$work/OwnO0ShiftRefinement.olean" OwnO0ShiftRefinement.lean >/dev/null
if ! audit="$(LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true OwnO0SignedShlRefinement.lean 2>&1)"; then
    printf '%s\n' "$audit"
    exit 1
fi
printf '%s\n' "$audit"
if ! printf '%s\n' "$audit" | awk '
    !/^.OwnO0SignedShlRefinement\.[A-Za-z0-9_]+. / { bad=1; next }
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
    END { if (bad || count != 11) exit 1 }
'; then
    echo "Unexpected signed-SHL Lean theorem report." >&2
    exit 1
fi
check_packet() {
    LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true --run OwnO0SignedShlRefinement.lean "$1"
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
    grep -Fxq 'OWN_O0_SIGNED_SHL_REJECTED' <<< "$output"
}
# For each width, independently mutate the actual retained bytes or binding.
for width in 8 16 32 64; do
    actual="$work/actual-$width"
    accepted="$(check_packet "$actual")"
    printf '%s\n' "$accepted"
    grep -Fxq 'OWN_O0_SIGNED_SHL_ACCEPTED' <<< "$accepted"
    awk '{$29=130; print}' "$actual" > "$work/guard_opcode"
    awk '{$17=1; print}' "$actual" > "$work/count_bound"
    awk '{$30=($30+1)%256; print}' "$actual" > "$work/branch_bytes"
    awk '{$37=($37+8)%256; print}' "$actual" > "$work/scratch_bytes"
    awk '{$43=232; print}' "$actual" > "$work/logical_right"
    awk '{$43=248; print}' "$actual" > "$work/arithmetic_right"
    # Missing required sign extension (narrow), or added NOP (i64).
    # Independently substitute the unsigned normalization, or add an
    # unnecessary MOVSX instruction at width 64.
    case "$width" in
      8)  awk '{NF=43; print}' "$actual" > "$work/suffix"
          awk '{$46=182; print}' "$actual" > "$work/wrong_suffix" ;;
      16) awk '{NF=43; print}' "$actual" > "$work/suffix"
          awk '{$46=183; print}' "$actual" > "$work/wrong_suffix" ;;
      32) awk '{NF=43; print}' "$actual" > "$work/suffix"
          awk '{NF=43; print $0 " 137 192"}' "$actual" > "$work/wrong_suffix" ;;
      64) awk '{print $0 " 144"}' "$actual" > "$work/suffix"
          awk '{print $0 " 72 15 190 192"}' "$actual" > "$work/wrong_suffix" ;;
    esac
    awk '{$4=$4+1; print}' "$actual" > "$work/trap_binding"
    awk '{$6=$6+1; print}' "$actual" > "$work/local_binding"
    awk '{$2=($2==8?16:8); print}' "$actual" > "$work/width_binding"
    for mutation in guard_opcode count_bound branch_bytes scratch_bytes         logical_right arithmetic_right suffix wrong_suffix trap_binding local_binding width_binding; do
        reject "$work/$mutation"
    done
    echo "Own O0 retained i$width finite-width left-shift packet admitted; eleven actual mutations rejected."
done
echo "Own O0 four signed finite-width left-shift packets admitted; 44 actual mutations rejected."
