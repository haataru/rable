# Independent fixed journal guest observation

On 2026-12-27 the exact fixture at revision
605cfbedd8c8b6095efbd914a9fe56dc49e48d9c was built under the pinned compiler
toolchain in Linux x86-64 / WSL2. Its separately reviewed prepare-only check
and one explicit boot both passed. The guest ran in QEMU 10.2.1 using TCG,
machine pc, CPU qemu64 and 64 MiB of guest RAM.

## Scope of the observed computation

The Rable component is the verified bounded record journal in
[range-buffer-codec](../examples/range-buffer-codec/), specifically the
scalar object export of journal_main.rb exercise. The existing independent
[journal_hosted.c](../examples/range-buffer-codec/journal_hosted.c) oracle
defines the transport and expected values. The object has no undefined
symbols and exactly one global scalar export. No operating-system code,
C runtime, Linux startup wrapper or arbitrary file access is part of the
Rable object or the guest.

The independent [test harness](../examples/freestanding/journal-guest/)
is handwritten assembly and linker metadata, not Rable-generated boot
code. It sets up a private identity-mapped stack and transitions the
32-bit Multiboot entry into x86-64 long mode before calling the Rable
function through the ordinary two-word SysV scalar ABI. The harness
outputs the actual full 64-bit status and value words via the fixed QEMU
debug port. The checker compared:

| Input transport words | Observed status | Observed value |
| --- | ---: | ---: |
| 4660, 5 | 0 | 1192965 |
| 65536, 0 | 1 | 0 |

The exact emitted trace was:

    RABLE-JOURNAL 1
    0000000000000000 0000000000123405
    0000000000000001 0000000000000000

The special fixture debug-exit reported the expected QEMU status 33, both
ordinary host output streams remained empty, and the checker exited
successfully. The one authorized guest run had no network, disk, guest
input, monitor or serial/parallel passthrough. It used the fixture's private
bounded debug trace, a time limit and a file-size limit; it did not launch
the generated image as a Linux program.

## Identity and reproduction

Prepare-only and boot both rebuilt the same verified scalar object and the
same linked ELF and flat image. The object, linked image and exact raw boot
bytes had the following SHA-256 values on both invocations:

| Artifact | SHA-256 |
| --- | --- |
| Journal scalar ET_REL object | c152315f9cefac0d4b4d044a7b89a4df9d596f9388bfe55315fa0b2487c2dbe2 |
| Statically linked x86-64 ET_EXEC | 0c4646bd66e274ff326cfa5ebe148b29a34d6868666850e1ee58ac1f0d7644b5 |
| Multiboot flat image | 55a10c1acc0a1bd5f0568e1b1428a5e0e64dab5fa7038287d431190e188d536b |

The checker verified the actual load memory geometry and zero-filled
intersegment padding against the ELF before boot, checked the Multiboot
header with grub-file, and required the three reviewed digests exactly
before starting QEMU. The artifact digests remained unchanged afterward.
These hashes record the reviewed environment/revision, not a promise of
cross-machine reproducibility; future candidates use their own reviewed
prepare-only hashes.

Use the [optional fixture instructions](../examples/freestanding/journal-guest/README.md)
with the existing disk-bounded build environment. The default script performs
preparation without boot. Boot remains explicit, and the existing hosted
freestanding CI is unchanged: no QEMU dependency or new mandatory job.

## What this does not establish

This is concrete freestanding execution of a representative bounded Rable
component in one isolated emulated guest, not a general bare-metal runtime
or verified boot mechanism. The assembly bootstrap, processor startup,
page tables, QEMU Multiboot loader and host are outside the source proof.
There is no result here for physical hardware, arbitrary inputs, interrupt
or concurrent execution, independent verification of the full machine
environment, dynamic heap allocation without an OS, or devices/schedulers.
It is not a Rable operating system, and it is not an official port of
Entire OS or any other OS. The broader functional MVP requirements remain
separate.
