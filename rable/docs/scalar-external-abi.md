# Checked external scalar freestanding ABI

The scalar object build exposes a small verified function to a native
C/assembly caller. It is separate from the existing parameterless
`build-object` and `rable_entry` convention.

```sh
rable build-scalar-object examples/scalar-abi/transport.rb --entry increment -o out/increment.o
rable build-linear-scalar-object input.rb --entry entry -o out/linear.o
```

The generated x86-64 ELF relocatable object exports exactly one text symbol,
`rable_entry_scalar`, and does not supply a process entry point. The caller
must use the System V AMD64 ABI and declare the exact arity selected during
the build. An entry taking one transported value has this C interface:

```c
#include <stdint.h>

typedef struct {
    uint64_t status;
    uint64_t value;
} ScalarResult;

extern ScalarResult rable_entry_scalar(uint64_t x);
```

This 16-byte result uses two integer return words, status in RAX and value in
RDX. Parameters are **always transported as full uint64_t words**, not narrow
C types. An eight-parameter entry uses eight such arguments; a zero-parameter
entry uses `(void)`. There is no output pointer, hidden memory argument or
arbitrary caller-controlled pointer. The export validates canonical transport
before calling the verified private function:

| Source type | Accepted incoming word | Successful result word |
|---|---|---|
| `i8/i16/i32` | exact sign extension of the narrow value | sign-extended |
| `u8/u16/u32` | exact zero extension | zero-extended |
| `i64/u64` | every 64-bit bit pattern, interpreted as signed/unsigned | full 64 bits |
| `bool` | 0 or 1 only | 0 or 1 |
| `()` | not a parameter | zero |

Status 0 means success with the canonical full result. Status 1 means at
least one invalid input word; value is zero and the private verified body is
not invoked. For example, an i8 value -128 must arrive as
`0xffffffffffffff80`; zero-extended `0x80` is invalid. The transport is
deliberately explicit, not an implicit casting or truncation API.

The selected root entry must be an admitted, ordinary nongeneric function
with explicit `#[total]` and `#[verified]`, zero to eight immutable scalar
parameters, a scalar or unit result, and no nontrivial `requires`. Arbitrary
precondition checking at the external boundary is not implemented. Reference,
array, record and sum external arguments/results are rejected. Admitted
internal helpers may be used. The module loader verifies the whole source
project before either object mode. Linear mode additionally demands the
independently checked linear certificate profile for source obligations and
never falls back to ordinary verification. This does not independently
certify Cranelift or the transport wrapper itself.

## Independent hosted test

```sh
bash tests/integration/check-scalar-abi.sh target/debug/rable
```

The script uses a native C compiler, `readelf`, `nm` and `timeout` on
Linux x86-64. It builds and links actual objects, checks the unique export,
absence of external dependencies and dynamic metadata, deterministic output,
and non-clobber behavior, and calls the exported functions. It checks full
64-bit values (including unsigned max and signed minima), noncanonical signed,
unsigned and boolean words, repeated calls, a zero-parameter entry, unit
return, a mixed-width eight-argument function using stack words, and a
saturating increment helper in a separate source module. Denied source
entries and unsupported linear certification cannot emit an object.

This is a concrete hosted ABI check for a small experimental external scalar
interface, not a kernel boot test or a universal proof of machine translation.
No claims are made about interrupts, red-zone constraints, MMIO, an allocator,
or arbitrary C memory.
