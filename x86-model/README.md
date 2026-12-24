# x86-model

A bounded interpreter for the x86-64 Linux executables emitted by Rable. Give it
the bytes of a static ELF and an instruction budget. It decodes the reached
instructions with `iced-x86` and steps its own machine state; it does not run
the binary on the host or consult Rable MIR, Cranelift or the proof checker.

## What it observes

The modeled Linux `exit` syscall yields the full 64-bit argument in RDI, the
low eight bits visible to a waiting parent, and the number of instructions
stepped. This distinction matters: returning 42 and returning 298 produce the
same process status, but different full results. Rable compares the observation
with its MIR interpreter during `rable validate`. The conversion from typed
Rable values to ABI words belongs to the compiler, not to this model.

The model runs one representative initial state, with a bounded stack and
file-backed read-only bytes. It handles the scalar instructions exercised by
the compiler (including direct calls, branches, integer arithmetic and
register/stack operations), not the full x86 instruction set. Unsupported
instructions, syscalls, memory accesses, or an exhausted instruction budget
return an error rather than a successful observation. Agreement on one run is
not a proof of compiler correctness. This is not a general-purpose Linux
loader or a sandbox for untrusted binaries.

## Build and use

Run these commands from this directory. The model tests construct their own ELF
fixtures and need no system assembler, linker or solver.

```sh
cargo test --locked
cargo run --locked --example observe -- path/to/rable.elf 100000
```

As a library, call `rable_x86_model::model_linux_elf(&bytes, fuel)`. The
`observe` example prints the observation only after a modeled exit:

```text
exit=42 exit_arg=298 instructions=9
```

The example accepts trusted fixtures up to 16 MiB; the caller sets the
instruction budget. Its process status reports inspection success or failure,
not the modeled program's exit code.
