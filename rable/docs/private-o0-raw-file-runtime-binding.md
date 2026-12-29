# Explicit raw FileBuffer fixed runtime correspondence

The normal FileBuffer report remains observation-only across its existing
configurations. The new, explicit `validate_experimental_own_raw_file_buffer_runtime`
report route is limited to the compiler-owned original mode
`(utf8=false, bulk=false, path_valid=false)`, with the same bounded source
proof and finite abstract reply history as the original FileBuffer model.
A proof selecting any other runtime configuration is rejected before
linkage. There is no implicit fallback. No arbitrary runtime object,
actual user path, file contents, generated execution, output image,
NativeReady marker or artifact publication is exposed.

The exact original mode000 diagnostic was guarded at 094458b5, 10 original
configuration objects, 3,865 lines in the complete diagnostic. This
candidate admits only the raw File object's observed 11 functions and 305
text relocation sites (214 PC32, 67 ABS32, 24 signed ABS32S). Each site in
the closed manifest has its original named text body, exact offset,
relocation kind, named private section role, addend and adjacent encoded
bytes. Actual ET_REL symbol/section anchors and all original sites must
match, including the zero relocation fields and non-overlap. This is
not a general relocation whitelist or decoding claim. All other allocated
original sections are rejected; the 11 original PC32 unwind references
are checked separately with the shared original section-anchor inventory.

The two original private initialized data sections are 520-byte STATE
and 392-byte FILES, each exact zero initialized except its observed
one-byte initial counter. Their unique local linked symbols must exactly
partition the loaded writable extent; both complete initializers and
loader-visible bytes are checked. The read-only original 15-byte
mergeable string section is also bound. Its two roles (empty string and
one nonempty string) must have exact bytes and correct separately
relocated addresses. The only possible admitted linked layouts are the
full original 15 bytes or 14 bytes with the empty string coalesced into
the nonempty string's final NUL. The source relocation sites for each
role remain separately checked; no generic section base masks are used.
Actual support for either layout remains to be demonstrated at the
guarded run; unknown layouts fail closed.

The binder computes actual PC32 / ABS32 / signed ABS32S field values
from each exact original role, addend and linked place. Every runtime
function's entire relocated body must correspond to the retained
compiler-owned ET_REL bytes, even if unused by the selected history.
The same shared independent loader and startup helper as the plain
Vector/scalar runtime checks executable and writable extents,
non-executing stack, mapping and exact startup call. Original caller
and exact call targets are independently checked in the existing File
candidate before and after the selected decoded history. This does
not prove arbitrary runtime semantics or the Rust compiler; linked
nonexecuted unwind rewrite/padding are not independently certified.
The report remains data-only and no bytes are exposed.

The normal regression covers a real nonfixture abstract basename and
nonempty destination, a complete selected reply schedule with exact
source report, and typed missing-open evidence; strict path-valid mode
rejects the explicit route while its old observation-only report works.
The raw original fixture regression substitutes only in-memory bytes:
both private initializers, fixed string, unused runtime functions, all
seven observed role/relocation-kind groups (both string roles), startup,
caller, original relocation kind/offset/anchor/addend, loader permissions
and extent. The original File, scalar, bulk and Vector model gates
and their feature isolation remain unchanged.

Exact no-launch guarded tests, never all ignored tests:

```sh
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-file-buffer-model --lib -- o0::implicit_file_owner_threshold_link::full_effects::normal::exact_raw_file_buffer_runtime_correspondence_rejects_mutations_no_launch --exact --nocapture --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-file-buffer-model --test own_o0_file_buffer_model
```

Also rerun scalar and Vector shared runtime mutations and their normal
integration tests, original File threshold/full effects and old scalar/bulk
owner/threshold/Vector histories as exact no-host tests, strict default and
standalone/joint features, and formatting. Source-only before assigned lane.
