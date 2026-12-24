# Validated dynamic byte prefixes

This example uses two independently owned Vec<u8> buffers and the
read-only source operation vec_utf8_valid(&owner). Empty buffers are valid,
including after reserving capacity without initializing any byte. The
first buffer contains ASCII and legal 2-, 3- and 4-byte scalar encodings
(the maximum Unicode scalar U+10FFFF is included). The second contains
an invalid surrogate encoding. Both owners are checked separately and
the initialized lengths and contents are compared after observation.
Capacity slack is not part of the text. All owned resources are released.

| Exit | Meaning |
| --- | --- |
| 42 | Both validation outcomes and initialized frames match. |
| 20 | A reservation was denied; no uninitialized bytes are observed. |

Exit 99 represents an internal inconsistency and is excluded by the
contract. The finite proof must therefore show the expected validity
outcomes and intact initialized contents for every modeled allocator
response. This is **byte-buffer observation**, not a source String type
or a borrowed heap view. Its complete validity predicate concerns encoding
only, not normalization or grapheme semantics.

Run from the repository root with the pinned compiler and host toolchain:

```sh
bash rable/tests/integration/check-owned-utf8-source.sh /absolute/path/to/rable
```

The acceptance test derives four alternate malformed-prefix cases from this
source: overlong, truncated, invalid continuation and isolated continuation.
The expected grammar classifications are checked by Python's strict UTF-8
decoder. Each actual static ELF must return 42 normally and 20 under a real Linux
512 KiB address-space restriction. Negative mutations claim a well-formed
second buffer is malformed, corrupt the first, observe the wrong owner,
exclude allocation denial, or validate a consumed owner. Both false
contracts and ownership misuse must be rejected before native publication.
The native observation is not a general machine-level proof.

The [text roadmap](../../docs/byte-buffer-text-roadmap.md) describes the
additional conditional owner transfer, explicit invalid offset, typed
String invariant and heap borrowing needed for a real owned source String.
