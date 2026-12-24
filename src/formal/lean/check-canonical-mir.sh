#!/usr/bin/env bash
# Independent canonical MIR framing model, then actual Rable fixtures.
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
if ! lean_output="$("$lean_bin" -DwarningAsError=true CanonicalMirModel.lean 2>&1)"; then
    printf '%s\n' "$lean_output" >&2
    exit 1
fi
printf '%s\n' "$lean_output"
if ! printf '%s\n' "$lean_output" | awk '
    !/^.CanonicalMirModel\.[A-Za-z0-9_]+. / { bad=1; next }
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
    echo "Unexpected Lean axiom or missing theorem report." >&2
    exit 1
fi

if [[ "${1:-}" == "--lean-only" ]]; then
    echo "Lean-only canonical MIR framing cross-check: 35 theorems checked."
    exit 0
fi
if [[ ! -x "$rable_bin" ]]; then
    echo "Build Rable first (cargo build --locked -p rable-cli), or set RABLE." >&2
    exit 1
fi

cd "$root"
base=../src/formal/lean/fixtures/canonical-mir
help_output="$("$rable_bin" --help 2>&1)"
if ! grep -Fq 'emit-mir' <<< "$help_output"; then
    echo "Canonical MIR CLI not implemented in this binary; use --lean-only." >&2
    exit 1
fi
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

check() {
    local source="$1" artifact="$2" expected="$3" wanted="$4" output code
    if output="$("$rable_bin" check-mir "$source" "$artifact" --json 2>&1)"; then
        code=0
    else
        code=$?
    fi
    printf '%s\n' "$output"
    [[ "$code" == "$wanted" ]]
    grep -Fq "\"status\":\"$expected\"" <<< "$output"
    grep -Fq '"proof_checked":false' <<< "$output"
    grep -Fq '"admitted":false' <<< "$output"
}
emit() {
    "$rable_bin" emit-mir "$1" -o "$2"
    [[ -s "$2" ]]
}

# Exact bytes across repeated fresh source lowering. This includes nested
# modules, a concrete generic record, typed field-array places, bitwise
# expressions, old snapshots, quantifier and runtime checks.
emit "$base/project/main.rb" "$tmp/project.rmir"
emit "$base/project/main.rb" "$tmp/project-again.rmir"
cmp "$tmp/project.rmir" "$tmp/project-again.rmir"
check "$base/project/main.rb" "$tmp/project.rmir" match 0

# A normal scalar source must also lower identically on every invocation.
emit "$base/simple.rb" "$tmp/simple.rmir"
emit "$base/simple.rb" "$tmp/simple-again.rmir"
cmp "$tmp/simple.rmir" "$tmp/simple-again.rmir"
check "$base/simple.rb" "$tmp/simple.rmir" match 0

# Changed source content and shifted source spans change exact identity.
cp -R "$base/project" "$tmp/changed"
sed -i 's/value:10/value:11/' "$tmp/changed/main.rb"
emit "$tmp/changed/main.rb" "$tmp/changed.rmir"
if cmp -s "$tmp/project.rmir" "$tmp/changed.rmir"; then
    echo "Changed typed source unexpectedly emitted identical MIR." >&2
    exit 1
fi
check "$tmp/changed/main.rb" "$tmp/project.rmir" different 1
check "$tmp/changed/main.rb" "$tmp/changed.rmir" match 0

{ printf '// shifted source span\n'; cat "$base/simple.rb"; } > "$tmp/shifted.rb"
emit "$tmp/shifted.rb" "$tmp/shifted.rmir"
if cmp -s "$tmp/simple.rmir" "$tmp/shifted.rmir"; then
    echo "Changed check spans unexpectedly emitted identical MIR." >&2
    exit 1
fi
check "$tmp/shifted.rb" "$tmp/simple.rmir" different 1

# Small ordinary damaged copies are not valid canonical artifacts.
cp "$tmp/simple.rmir" "$tmp/trailing.rmir"
printf '\x00' >> "$tmp/trailing.rmir"
head -c -1 "$tmp/simple.rmir" > "$tmp/truncated.rmir"
printf 'not a canonical MIR artifact\n' > "$tmp/unknown.rmir"
for artifact in trailing truncated unknown; do
    check "$base/simple.rb" "$tmp/$artifact.rmir" error 1
done

# Structural equality of a typed program does not certify its contract.
emit "$base/false_contract.rb" "$tmp/false.rmir"
check "$base/false_contract.rb" "$tmp/false.rmir" match 0
if output="$("$rable_bin" verify "$base/false_contract.rb" 2>&1)"; then
    printf '%s\n' "$output" >&2
    echo "Unexpected proof admission of false contract." >&2
    exit 1
fi
printf '%s\n' "$output"
grep -qi 'refuted' <<< "$output"
grep -qi 'ensures' <<< "$output"
echo "Independent canonical MIR framing check passed: 35 Lean theorems, exact repeated emission, changed source/span rejection, three malformed copies, and separate proof rejection."
