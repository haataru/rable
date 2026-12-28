# Private path-pair writer runtime object

The new isolated `rable_buffer_path_pair` opt-in requires both the
existing read-only file ABI and strict path predicate; it rejects all
other optional modes. No production source/linker route selects it.
The existing read-only object, file calls and ordinary entry remain
unchanged outside this explicit mode.

- `rable_path_pair_validate(input,output)`: validates both live initialized
  Buffer prefixes, strict UTF8/nonempty/NUL-free at most 32 bytes, then
  compares lexical equality. Status 0 distinct, 128 input invalid,
  129 output invalid, 130 same, -2 stale/invalid owner. No effect or
  authorization token: a sealed driver must retain these independently
  owned prefixes unchanged, and invoke validation before acquisition.
  The existing startup snapshot supplies lengths and exact bytes; its
  model must still be connected to these actual calls.
- Reader uses existing pinned regular readonly File ABI. In this mode
  reader tags are binary 10 followed by a nonreused 62-bit sequence;
  create-new refuses any still-live reader, and reader-open refuses
  a still-live writer.
- `rable_file_create_new(path)`: separate singleton writer owner and
  62-bit nonreused token sequence with binary tag 11, never a raw fd.
  Validates path again. Fixed Linux openat flags O_WRONLY, O_CREAT,
  O_EXCL, O_NOFOLLOW, O_CLOEXEC, O_NOCTTY, exact requested mode 0600
  (actual permissions are also subject to the process umask; not executable; separate future executable publication policy).
  No truncation, caller flags, deletion, rename or retry.
  After create, require regular type and the existing filesystem
  allowlist, else consume the unpublished descriptor. This refusal
  can leave the newly created empty file. 1 generic open refusal,
  2 invalid path buffer, 3 bad path, 4 owner/sequence limit or reader
  live, 5 exists, 6 post-create validation refused with ordinary
  successful cleanup, 7 ordinary cleanup close error, 8 protocol.
  Only tag 11 publishes a Writer.
- `rable_file_write_from(writer,source,start,requested)`: both tokens
  are live in their distinct domains, source length 1..312, start equals
  positively acknowledged offset, 1..8 bytes within the current
  eight-byte chunk residual and initialized source length. First
  valid request binds source token+length, which must remain unchanged.
  Source byte immutability is an additional sealed driver/observer
  obligation, not enforced against other arbitrary runtime calls.
  Positive count advances exact offset; zero or ordinary error (-10)
  terminates writes; malformed/EBADF (-11) is protocol, not an ordinary
  reply. Invalid handles -2/-12 and invalid geometry -4 do not perform
  I/O. No extra write after a terminal reply or after completion.
- `rable_file_writer_close(writer)`: consumes only that exact writer,
  0 success, -10 ordinary close error after consumption, -11 protocol,
  -2 invalid token. Never retry.

The build-only object checks exact sixteen function exports (base eight,
readonly three, path predicate one, new four), no unresolved imports,
incompatible config rejection and separate old readonly object.
A native prefix/driver, independent syscall observer, exact full/short
reply gate and fixed physical run are **not included here**.
No user file was read or written and no generated runtime was launched.
This is not a namespace sandbox: trust the caller's parent directory
and kernel regular-file semantics; external mutation and durability
remain outside this protocol. A partial write may leave an accepted
prefix in the new file and a close error is not proof of persistence.

The path-pair-only Buffer and State use repr(C), with compile-time
32-byte row geometry (token/base/capacity/len at offsets 0/8/16/24)
and 16 rows plus next-token word = 520 bytes, initialized all zero
except next-token=1. The linked symbol is exact writable data, not a
source-facing capability. The observer must inspect actual mapped bytes
at every ownership boundary; the label does not grant authority.
The old readonly/buffer layouts and exports are unchanged.
