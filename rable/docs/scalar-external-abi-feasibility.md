# Checked external scalar ABI: independent feasibility experiment

**Result: supported by the current pinned Cranelift x86-64 System V target.**
This is an isolated experiment, not an implemented Rable CLI command or a
proof of the production compiler. The test constructs a small ordinary
private identity helper and a raw Cranelift wrapper with canonical scalar
range guards. Its two status/value results are independent of the existing
Rable one-word closed entry ABI.

## Configuration and observed convention

- Cranelift 0.116.1, `x86_64-unknown-none-elf`, explicit System V signature.
- Each argument uses ordinary `I64`; the two ordinary result values are
  also `I64`. No `StructReturn` argument, hidden pointer, pointer-valued
  source parameter, or external memory access was added.
- Default pinned `enable_multi_ret_implicit_sret=false` and
  `enable_llvm_abi_extensions=false` were asserted in the experiment. The
  inspected x64 ABI backend maps normal first/second integer return
  registers to RAX/RDX, respectively. If a future backend changes either
  policy, this actual host compatibility test should gate adoption.
- Normal C host declaration:

  ```c
  #include <stdint.h>
  typedef struct {
      uint64_t status;
      uint64_t value;
  } RableScalarResult;
  /* Example for a one-word selected entry. */
  extern RableScalarResult rable_entry_scalar(uint64_t a);
  ```

  The test checks the struct is 16 bytes. An embedding caller must use the
  full-width transport type rather than a narrow C integer/bool parameter.
  This is the proposed **separate** scalar ABI; it must not replace the
  parameterless single-result `rable_entry`.

- The eight-argument emitted sample uses the existing first six System V
  registers and two stack words (read at RBP+16 and RBP+24 after saving RBP).
  `objdump -dr` shows validation branches preceding the private helper
  call. Failure returns RAX=1, RDX=0; success calls the local helper, moves
  its scalar RAX into RDX, and clears RAX to status zero. Both real C and
  direct assembly callers observed exactly that ordering and full words,
  with no hidden return pointer.
- Each experimental object was independently inspected as ELF64 ET_REL,
  exact one global `rable_entry_scalar`, no undefined symbols. The compiled
  C harness may link its own ordinary host runtime; no such import belongs
  to the tested object. The assembly host is statically linked and its
  Linux syscall belongs solely to the external test harness.

## Reproduce

```sh
cargo test -p rable-codegen --test scalar_abi_feasibility -- --nocapture
```

The test emits ten objects: one for each of the nine scalar types and one
zero-word signature (Unit result sentinel), plus an eight-word mixed signature. It compares
signed range guards, unsigned maximum checks, and bool 0/1 checks against
an independent bit-pattern canonicalization criterion, including exact
signed minima/maxima, narrow sign-extension mismatches, unsigned one-past
maximums, high-word patterns, bool 2, full-width signed/unsigned words,
and zero result. The eight-word cases perturb each argument position
independently, including both stack arguments. These are representative
boundary classes, not enumeration of all 2^64 possible words.

A separate assembly caller performs three success/failure pairs. It checks
RAX and RDX immediately and verifies original RSP, a caller stack canary,
RBX, RBP, R12, R13, R14, and R15 after each call. Success returns the exact
u64 maximum; failure rejects a noncanonical seventh argument and returns
status 1/value 0. The sample wrapper allocates 48 bytes after saved RBP
(16 bytes outgoing stack arguments and saved R12/R14/R15 storage/padding);
the helper uses a conventional saved-RBP prologue. At aligned caller call
sites this sample preserves 16-byte alignment. No universal frame,
red-zone, or interrupt claim follows.

## Production implications and limits

This experimentally supports the proposed C-compatible two-I64 result
convention with **no hidden result pointer**. The production compiler must
still independently select an explicitly admitted typed entry, reject
noncanonical words before calling its body, reject unsupported
preconditions, keep the result scalar and exact, verify the wrapper and
serialized object, preserve atomic no-clobber publication, and retain the
existing one-result ABI. These are not accomplished merely by selecting the
correct Cranelift calling convention. The experiment neither verifies
Rable contracts nor proves codegen equivalence for every possible wrapper,
and makes no claim about external pointer transport, host memory, interrupts,
bare-metal boot, or arbitrary stack allocation.
