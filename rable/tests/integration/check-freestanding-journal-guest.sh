#!/usr/bin/env bash
# Separate, opt-in fixed bare guest acceptance; not part of ordinary tests.
# Default only prepares and inspects the flat Multiboot image. It never
# runs the emitted image on Linux or enters a guest without --boot.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="${1:-target/debug/rable}"
mode="${2:---prepare-only}"
if [[ "$mode" == --prepare-only ]]; then
    [[ $# -le 2 ]]
elif [[ "$mode" == --boot ]]; then
    # A separate, reviewed prepare-only invocation provides the exact
    # object and two linked-image hashes. Refuse a different rebuild.
    [[ $# -eq 5 && "$3" =~ ^[0-9a-f]{64}$ && "$4" =~ ^[0-9a-f]{64}$ && "$5" =~ ^[0-9a-f]{64}$ ]]
else
    exit 64
fi
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
test -x "$driver"
driver="$(realpath -e "$driver")"
for tool in as ld objcopy nm readelf grub-file python3 sha256sum realpath; do
    command -v "$tool" >/dev/null || { echo "missing $tool" >&2; exit 1; }
done
if [[ "$mode" == --boot ]]; then
    for tool in qemu-system-x86_64 timeout prlimit cmp; do
        command -v "$tool" >/dev/null || { echo "missing $tool" >&2; exit 1; }
    done
fi
root="$(realpath -e "${TMPDIR:-/tmp}")"
tmp="$(mktemp -d "$root/rable-journal-guest.XXXXXXXX")"
cleanup() {
    # Delete only this private mktemp workspace, not a supplied path.
    if [[ -d "$tmp" && ! -L "$tmp" && "$(realpath -e "$tmp")" == "$root"/rable-journal-guest.* ]]; then
        rm -rf -- "$tmp"
    fi
}
trap cleanup EXIT
source=examples/range-buffer-codec/journal_main.rb
harness=examples/freestanding/journal-guest
"$driver" build-scalar-object "$source" --entry exercise -o "$tmp/journal.o"
header="$(readelf -W -h "$tmp/journal.o")"
grep -Eq '^  Class:[[:space:]]+ELF64$' <<<"$header"
grep -Eq '^  Type:[[:space:]]+REL \(Relocatable file\)$' <<<"$header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' <<<"$header"
symbols="$(nm --format=posix -g --defined-only "$tmp/journal.o")"
awk 'NF { if ($1 != "rable_entry_scalar" || $2 != "T") bad=1; ++n }
     END { if (bad || n != 1) exit 1 }' <<<"$symbols"
test -z "$(nm --format=posix --undefined-only "$tmp/journal.o")"
sha256sum "$tmp/journal.o" > "$tmp/journal.sha"
as --64 -o "$tmp/boot.o" "$harness/boot.S"
# No C object, loader, startup objects, dynamic library or second program.
ld -m elf_x86_64 -static --no-undefined --fatal-warnings -z noexecstack \
    -z max-page-size=0x1000 -T "$harness/link.ld" \
    -o "$tmp/journal.elf" "$tmp/boot.o" "$tmp/journal.o"
sha256sum -c "$tmp/journal.sha"
test -z "$(nm --format=posix --undefined-only "$tmp/journal.elf")"
readelf -W -h "$tmp/journal.elf" | grep -Eq '^  Type:[[:space:]]+EXEC'
# Address fields permit direct loading of the raw physical bytes by the
# QEMU Multiboot v1 loader. No GRUB ISO, disk mount or initrd is needed.
objcopy -O binary "$tmp/journal.elf" "$tmp/journal.bin"
grub-file --is-x86-multiboot "$tmp/journal.bin"
# Independently check the two binary headers and actual linked LOAD extent.
# The load/zero ranges and the 32-bit entry must match exactly, not merely
# contain a magic number. No contributed source or target process runs.
python3 - "$tmp/journal.elf" "$tmp/journal.bin" <<'PY'
from pathlib import Path
import struct
import sys
elf_path, flat_path = (Path(p) for p in sys.argv[1:])
assert elf_path.stat().st_size <= 16 * 1024 * 1024
assert 32 <= flat_path.stat().st_size <= 4 * 1024 * 1024
elf, flat = elf_path.read_bytes(), flat_path.read_bytes()
assert elf[:7] == b"\x7fELF\x02\x01\x01"
etype, machine, _ = struct.unpack_from("<HHI", elf, 16)
entry, phoff = struct.unpack_from("<QQ", elf, 24)
phsize, phnum = struct.unpack_from("<HH", elf, 54)
assert (etype, machine, phsize) == (2, 62, 56) and phnum == 2
magic, flags, checksum, hdr, start, end, zeroend, mbentry = struct.unpack_from("<8I", flat)
assert magic == 0x1badb002 and flags == 0x10003
assert (magic + flags + checksum) % (1 << 32) == 0
assert start == hdr == 0x100000 and end == start + len(flat)
assert start <= entry == mbentry < end <= zeroend < 0x1000000
loads = []
for i in range(phnum):
    typ, flags, offset, vaddr, paddr, filesz, memsz, align = struct.unpack_from(
        "<IIQQQQQQ", elf, phoff + i * phsize)
    assert typ == 1 and vaddr == paddr and filesz <= memsz
    assert start <= paddr <= paddr + filesz <= end and paddr + memsz <= zeroend
    assert offset + filesz <= len(elf)
    assert flat[paddr-start:paddr-start+filesz] == elf[offset:offset+filesz]
    loads.append((flags, paddr, filesz, memsz))
assert [l[0] for l in loads] == [5, 6]
assert loads[0][1] == start
assert loads[0][1] + loads[0][3] <= loads[1][1]
# objcopy must not add hidden nonzero bytes between the load segments.
rx_end = loads[0][1] + loads[0][2] - start
rw_start = loads[1][1] - start
assert not any(flat[rx_end:rw_start])
assert loads[1][1] + loads[1][2] == end
assert loads[1][1] + loads[1][3] == zeroend
assert loads[0][1] <= entry < loads[0][1] + loads[0][2]
print("Exact static ELF/Multiboot flat-load geometry checked.")
PY
chmod 0400 "$tmp/journal.elf" "$tmp/journal.bin"
sha256sum "$tmp/journal.elf" "$tmp/journal.bin" > "$tmp/image.sha"
object_sha="$(sha256sum "$tmp/journal.o" | awk '{print $1}')"
elf_sha="$(sha256sum "$tmp/journal.elf" | awk '{print $1}')"
flat_sha="$(sha256sum "$tmp/journal.bin" | awk '{print $1}')"
printf 'journal_object_sha256=%s\njournal_elf_sha256=%s\njournal_flat_sha256=%s\n' "$object_sha" "$elf_sha" "$flat_sha"
if [[ "$mode" == --prepare-only ]]; then
    echo "Journal guest image prepared and inspected only; no boot or execution observed."
    exit 0
fi
# Explicit boot must independently reproduce exactly the bytes reviewed.
[[ "$object_sha" == "$3" && "$elf_sha" == "$4" && "$flat_sha" == "$5" ]] || {
    echo 'refusing boot: checked candidate differs from reviewed hashes' >&2
    exit 1
}
# Explicit boot only. No host files/drives exposed as guest storage, no NIC,
# monitor, serial/parallel pass-through, input or external guest image.
# Capture only the bounded scratch debug-port trace and process diagnostics.
printf 'RABLE-JOURNAL 1\n0000000000000000 0000000000123405\n0000000000000001 0000000000000000\n' > "$tmp/expected"
sha256sum -c "$tmp/image.sha"
status=0
timeout --signal=TERM --kill-after=2s 20s \
    prlimit --core=0:0 --fsize=1048576:1048576 -- \
    qemu-system-x86_64 -no-user-config -nodefaults -machine pc,accel=tcg \
    -cpu qemu64 -m 64M -display none -monitor none -serial none -parallel none \
    -nic none -no-reboot \
    -chardev "file,id=journal,path=$tmp/guest.trace" \
    -device isa-debugcon,iobase=0xe9,chardev=journal \
    -device isa-debug-exit,iobase=0xf4,iosize=0x04 \
    -kernel "$tmp/journal.bin" </dev/null >"$tmp/qemu.out" 2>"$tmp/qemu.err" || status=$?
sha256sum -c "$tmp/image.sha"
sha256sum -c "$tmp/journal.sha"
if [[ "$status" != 33 ]]; then
    printf 'Guest did not reach its fixed observation exit (status %s).\n' "$status" >&2
    cat "$tmp/qemu.err" >&2
    exit 1
fi
cmp "$tmp/expected" "$tmp/guest.trace"
test ! -s "$tmp/qemu.out"
test ! -s "$tmp/qemu.err"
printf 'Isolated QEMU x86-64 guest: both full scalar result words match the independent journal oracle.\n'
