# Independent fixed-address freestanding object link observation

This experiment is **Linux-hosted**, not a boot or bare-metal demonstration.
The original hosted experiment did not use QEMU, GRUB tooling or an emulator. The fixed
GNU assembler/linker harness in `compiler/rable-codegen/tests/freestanding_linker_harness.rs`
uses an independently supplied entry (outside the compiler's proof model),
chooses an ET_EXEC entry address and links the verified scalar ET_REL object
without libc, dynamic linking or unresolved imports. The harness executes as
an ordinary Linux user process; its only syscall is process exit.

The regression checks the input object is little-endian ELF64 x86-64 ET_REL
with no entry point, one expected scalar export and no unresolved symbols. It
statically links a fixed entry at `0x401000`, with an RX load segment and a
non-executable RW stack and no dynamic loader or dynamic symbol machinery.
The actual process independently compares both complete 64-bit return words
for four cases, crossing the six-register/two-stack argument boundary. It
checks canonical signed and unsigned inputs, two rejected noncanonical words,
and a complete all-bits-set return. The expected observations are independently
checked against Rable's MIR scalar-entry reference model before executing the
host image.

The handwritten entry shim and linker script are not formally verified. This
does not show bootloader correctness, CPU startup, interrupt safety, physical
memory mappings, platform I/O, or the absence of all future backend errors.
No QEMU installation or boot attempt was made for this hosted experiment. A separate [fixed journal guest observation](freestanding-guest-observation.md) later exercised a different verified scalar object in an isolated QEMU boot; it is not a property of the hosted harness described here.
