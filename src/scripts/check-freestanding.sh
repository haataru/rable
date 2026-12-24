#!/usr/bin/env bash
# Inspect independently emitted objects, then execute a fixed hosted Linux
# harness. This is not a boot test and the emitted object has no Linux entry.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../rable"
driver="${1:-target/debug/rable}"
test -x "$driver"
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]]
for tool in as ld nm readelf timeout; do
    command -v "$tool" >/dev/null
done
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

cat > "$tmp/hosted-start.S" <<'ASM'
    .text
    .global _start
    .type _start, @function
_start:
    call rable_entry
    mov %rax, %rdi
    mov $60, %eax
    syscall
    .size _start, .-_start
    .section .note.GNU-stack,"",@progbits
ASM
as --64 -o "$tmp/hosted-start.o" "$tmp/hosted-start.S"

check_metadata() {
    local object="$1" header symbols undefined sections defined
    header="$(readelf -W -h "$object")"
    printf '%s\n' "$header"
    grep -Eq '^  Class:[[:space:]]+ELF64$' <<< "$header"
    grep -Eq '^  Type:[[:space:]]+REL \(Relocatable file\)$' <<< "$header"
    grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' <<< "$header"
    symbols="$(nm --format=posix -g --defined-only "$object")"
    printf '%s\n' "$symbols"
    # Exactly one externally visible text definition.
    awk 'NF { if ($1 != "rable_entry" || $2 != "T") bad=1; ++n }
         END { if (bad || n != 1) exit 1 }' <<< "$symbols"
    undefined="$(nm --format=posix --undefined-only "$object")"
    if [[ -n "$undefined" ]]; then
        printf 'Unexpected undefined symbol(s):\n%s\n' "$undefined" >&2
        return 1
    fi
    defined="$(nm --format=posix --defined-only "$object")"
    if awk '$1 == "_start" {found=1} END {exit !found}' <<< "$defined"; then
        echo "Object unexpectedly defines a process entry symbol." >&2
        return 1
    fi
    sections="$(readelf -W -S "$object")"
    if grep -Eq '[[:space:]]\.(interp|dynamic)[[:space:]]' <<< "$sections"; then
        echo "Object unexpectedly contains dynamic runtime metadata." >&2
        return 1
    fi
    # Ordinary internal relocations are permitted in an ET_REL file.
    readelf -W -r "$object"
}

check_hosted() {
    local source="$1" entry="$2" expected="$3" mode="${4:-build-object}" object image status
    object="$tmp/$mode-$entry.o"
    image="$tmp/$mode-$entry-hosted"
    "$driver" "$mode" "$source" --entry "$entry" -o "$object"
    test -s "$object"
    check_metadata "$object"
    # Link only with the fixed wrapper; no startup objects, dynamic loader,
    # C library, or unrelated input. The wrapper's Linux syscall is a test
    # observation mechanism, not part of the freestanding object.
    ld -m elf_x86_64 -static --no-undefined -z noexecstack -e _start \
        -o "$image" "$tmp/hosted-start.o" "$object"
    if timeout 5s "$image" > "$tmp/out" 2> "$tmp/err"; then
        status=0
    else
        status=$?
    fi
    if [[ "$status" != "$expected" ]]; then
        printf 'Hosted exit mismatch for %s: expected %s, got %s\n' "$entry" "$expected" "$status" >&2
        cat "$tmp/err" >&2
        return 1
    fi
    test ! -s "$tmp/out"
    test ! -s "$tmp/err"
    printf 'Hosted Linux observation agrees: %s -> exit %s\n' "$entry" "$status"
}

check_rejected() {
    local source="$1" entry="$2" needle="$3" object output status
    object="$tmp/rejected.o"
    test ! -e "$object"
    if output="$("$driver" build-object "$source" --entry "$entry" -o "$object" 2>&1)"; then
        printf 'Unexpected object admission: %s (%s)\n%s\n' "$source" "$entry" "$output" >&2
        return 1
    else
        status=$?
    fi
    printf '%s\n' "$output"
    [[ "$status" == 1 ]]
    grep -Fq "$needle" <<< "$output"
    test ! -e "$object"
}

check_hosted examples/freestanding/entry.rb boot_value 42
check_hosted examples/freestanding/entry.rb boot_value 42 build-linear-object
check_hosted examples/freestanding/signed.rb signed_value 249
check_hosted examples/freestanding/aggregate_helpers.rb compute 17
check_hosted examples/freestanding/unit.rb unit_entry 0

check_rejected examples/freestanding/entry.rb missing 'missing freestanding entry function'
check_rejected examples/freestanding/negative/parameterized.rb entry 'must be parameterless'
check_rejected examples/freestanding/negative/missing_total.rb entry 'requires explicit #[total] and #[verified]'
check_rejected examples/freestanding/negative/missing_verified.rb entry 'requires explicit #[total] and #[verified]'
check_rejected examples/freestanding/negative/conditional_precondition.rb entry 'empty or literal-true preconditions'
check_rejected examples/freestanding/negative/aggregate_result.rb entry 'unsupported freestanding entry result type'
check_rejected examples/freestanding/negative/false_contract.rb entry 'refuted'

# Publication must not clobber an existing destination.
printf 'preserve this file\n' > "$tmp/existing.o"
if "$driver" build-object examples/freestanding/entry.rb --entry boot_value -o "$tmp/existing.o"; then
    echo "Unexpected overwrite of existing object destination." >&2
    exit 1
fi
printf 'preserve this file\n' > "$tmp/expected"
cmp "$tmp/expected" "$tmp/existing.o"
echo "Freestanding object metadata, hosted observations and rejection checks passed (no boot test)."
