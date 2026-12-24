#!/usr/bin/env bash
# Independent replay mathematics and source-derived portable proof admission.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../rable" && pwd)"
lean_bin="${LEAN:-lean}"
rable_bin="${RABLE:-$root/target/debug/rable}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

cd "$here"
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
if [[ "$version" != *"version 4.19.0,"* ]]; then
    echo "Expected Lean 4.19.0 (see lean-toolchain)." >&2; exit 1
fi
# Compile our earlier independent positive weighted row proof into the private
# temporary directory; no generated Lean file is added to the repository.
"$lean_bin" -DwarningAsError=true -o "$tmp/LinearCertificateModel.olean" LinearCertificateModel.lean
if ! lean_output="$(LEAN_PATH="$tmp" "$lean_bin" -DwarningAsError=true PortableProofModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2; exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.PortableProofModel\.[A-Za-z0-9_]+. / { bad=1; next }
    seen[$0]++ { bad=1; next }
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
    END { if (bad || count != 35) exit 1 }
'; then
    echo "Unexpected Lean axiom or missing theorem report." >&2; exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only portable proof cross-check: 35 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
check_admitted() {
    local source="$1" artifact="$2" report
    report="$("$rable_bin" check-portable "$source" "$artifact" --json)"
    printf '%s\n' "$report"
    python3 -c '
import json,sys
r=json.load(sys.stdin)
assert r["schema_version"]==1 and r["status"]=="verified" and r["admitted"] is True
assert r["solver_used"] is False
assert r["stage"] is None and r["message"] is None
assert r["queries"] == r["sat_witnesses"] + r["unsat_certificates"]
assert r["sat_witnesses"] > 0 and r["unsat_certificates"] > 0
' <<< "$report"
}
check_rejected() {
    local source="$1" artifact="$2" stage="$3" report rc=0
    report="$("$rable_bin" check-portable "$source" "$artifact" --json)" || rc=$?
    [[ "$rc" == 1 ]]
    printf '%s\n' "$report"
    python3 -c '
import json,sys
r=json.load(sys.stdin)
assert r["status"]=="error" and r["admitted"] is False and r["solver_used"] is False
assert r["stage"]==sys.argv[1]
assert r["queries"] is None and r["message"]
' "$stage" <<< "$report"
    if "$rable_bin" build-portable "$source" "$artifact" -o "$tmp/denied-native"; then
        echo "Unexpected native admission for a rejected artifact." >&2; return 1
    fi
    [[ ! -e "$tmp/denied-native" ]]
}
positive() {
    local name="$1" source="$2" expected="$3" rc=0 output
    "$rable_bin" generate-portable "$source" -o "$tmp/$name.rprf"
    check_admitted "$source" "$tmp/$name.rprf"
    "$rable_bin" build-portable "$source" "$tmp/$name.rprf" -o "$tmp/$name.native"
    "$tmp/$name.native" || rc=$?
    [[ "$rc" == "$expected" ]]
    echo "Portable native exit: $rc"
    output="$("$rable_bin" validate "$source" 2>&1)"
    printf '%s\n' "$output"
    grep -Fxq "MIR and native exit agree: $expected" <<< "$output"
    grep -Fq "MIR and decoded ELF model agree on full return (exit $expected," <<< "$output"
    cp "$tmp/$name.rprf" "$tmp/$name.saved"
    if "$rable_bin" generate-portable "$source" -o "$tmp/$name.rprf"; then
        echo "Unexpected overwrite of existing evidence." >&2; return 1
    fi
    cmp "$tmp/$name.rprf" "$tmp/$name.saved"
}

positive guarded examples/linear/guarded.rb 6
cp -R ../src/formal/lean/fixtures/portable-proof/module "$tmp/module"
positive module "$tmp/module/main.rb" 42

# Fresh source must still match the exact canonical MIR. A changed ordinary
# child contract is stale evidence even though the same file paths are used.
sed -i 's/x\*2+1/x*2+2/' "$tmp/module/helper.rb"
check_rejected "$tmp/module/main.rb" "$tmp/module.rprf" replay
printf 'RABLEPRF' > "$tmp/truncated.rprf"
check_rejected examples/linear/guarded.rb "$tmp/truncated.rprf" artifact
for source in examples/linear/negative/nonlinear.rb examples/negative/off_by_one.rb examples/bitwise/linear_unsupported.rb; do
    if "$rable_bin" generate-portable "$source" -o "$tmp/unsupported.rprf"; then
        echo "Unexpected portable admission: $source" >&2; exit 1
    fi
    [[ ! -e "$tmp/unsupported.rprf" ]]
done
echo "Portable proof cross-check passed: 35 Lean theorems, two portable native fixtures and five rejected cases."
