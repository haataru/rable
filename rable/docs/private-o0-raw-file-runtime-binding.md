# Explicit raw FileBuffer fixed runtime correspondence

The normal FileBuffer report remains observation-only across its existing
configurations. The new, explicit `validate_experimental_own_raw_file_buffer_runtime`
report route is limited to the compiler-owned original mode
`(utf8=false, bulk=false, path_valid=false)`, with the same bounded source
proof and finite abstract reply history as the original FileBuffer model.
A proof selecting any other runtime configuration is rejected before
linkage. There is no implicit fallback. No arbitrary runtime object,
actual user path, file contents, generated execution, NativeReady marker
or artifact publication is exposed by either report.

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
The guarded original d131d93a run demonstrated the merged 14-byte
layout (the empty string resolves to the trailing NUL). Unknown layouts
fail closed.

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
The report remains data-only and no bytes are exposed by either report.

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

## Separate path-valid runtime report (mode001)

The explicit `validate_experimental_own_path_valid_file_buffer_runtime`
report is a separate closed mode for proof-derived path-valid operations
with no standalone UTF-8 or bulk operation. It checks the original
source bounds and abstract basename/finite reply policy. Raw mode000,
UTF-8 modes and bulk modes reject this entry; no observation-only or raw
fallback. The existing report APIs retain their respective authorities:
observation-only has neither runtime fact, explicit raw returns only raw
facts, explicit path-valid only path-valid facts. There is still no
path-valid linked artifact or native admission. Raw linked data remains
limited to the accepted raw mode000.

The original guarded metadata diagnostic 094458b5 showed that all eleven
normalized raw text relocation site tuples in mode001 exactly equal the
mode000 site tuples (function, width, offset, kind, section role, addend and
adjacent original encoded bytes). Every actual site is independently
checked again. A separate twelfth path-valid body has 21 exact additional
sites: 16 relative STATE, 2 signed absolute STATE, and 3 signed absolute
table-role references with zero addends. Mode001 therefore has 326 text
relocations (230 PC32 / 67 ABS32 / 29 signed ABS32S), twelve functions
and twelve original unwind references. Mode000 continues to require
its unchanged closed eleven-function/305-site inventory, no tables.

Three distinct, separately anchored, original read-only switch tables
are exactly 21 bytes each (63 bytes total), aligned 8/1/1, with exact
initializer identities from the diagnostic. They must be present in their
original named sections, have no relocations, and each actual signed
absolute table site must refer to its original unique section anchor.
The candidate independently requires the linked read-only section to
contain the exact original fixed string bytes (14 merged or 15 unmerged)
followed by checked zero padding to alignment 8 and the three original
table initializers in their exact original order. Table addresses are
derived from these distinct bound extents, not imported from the linked
relocation fields. The entire expected read-only composition is 79 bytes
(14/15 strings + 2/1 zero padding + 63 tables); the loaded bytes and
read-only permissions must correspond. Unknown layouts fail closed.
This strict layout must still be verified in the assigned guarded run;
metadata alone does not establish linked behavior. STATE/FILES, caller,
startup, complete runtime instructions and original unwind references
retain the same exact independent checks. No proof of arbitrary runtime
semantics or nonexecuted unwind rewrite.

The new ordinary report regression exercises both completed and typed
missing-open histories on the independent path-valid source and the
original abstract locally rejected invalid UTF-8 path; no open is invented
for the latter. It checks explicit raw/path-valid mode rejection and raw
linked artifact rejection for the path-valid proof. The exact unit
regression substitutes only in-memory table bytes, table order, padding,
all three actual table displacement fields, original RELA fields and
loader permissions, original startup/caller and cross-mode objects.
No actual user path, release artifact or generated execution is involved.

Exact new guarded no-launch test:

```sh
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-file-buffer-model --lib -- o0::implicit_file_owner_threshold_link::full_effects::normal::exact_path_valid_file_runtime_correspondence_rejects_table_and_relocation_mutations_no_launch --exact --nocapture --test-threads=1
```

## Immutable linked raw File model data

The same explicit `own-o0-file-buffer-model` feature supports
`compile_experimental_own_raw_file_buffer_linked(proof, policy)`, returning
`OwnO0RawFileBufferLinkedArtifact`. It reuses the exact checked model
candidate of the raw runtime report; unsupported runtime configurations
reject this linked route rather than entering the observation-only gate.
The original abstract basename/source history envelope and policy remain
unchanged. One privately linked mode-0400 inode is decoded, checked,
independently read back in full, checked again and removed before data
can leave. No relinked substitute image, pathname, runtime-input selector,
generated process, NativeReady token or publication method is provided.

The immutable image is accompanied by its original borrowed proof identity,
distinct retained policy, exact runtime source object bytes and seal,
whole original linked bytes and independent readback, full source
report / event counts / runtime correspondence and complete decoded
observation with its seal. The data getter conveys only immutable model
bytes; this is not authorization for native execution or a different
reply policy. A missing allocation/open/read/close response remains a
typed incomplete prefix, not an ordinary returned result.

The artifact's `check_binding` rederives the exact source proof-bound
caller and all allowed source histories, selected source replay and
abstract basename, rechecks the full stored decoded source/owner/descriptor/
storage/call correspondence and compares independent exact raw runtime
and loaded state/string/startup binding on the same image. All complete
and pending machine observations are from the single construction gate;
no new generated process or linker image is invoked during this check.

Normal tests independently parse distinct source local names yielding
the same linked bytes and source behavior but reject detached proof
identity; two different abstract basenames give different code with
the same status, and a pending-open policy on the same source retains
identical linked bytes with typed incomplete evidence. The unit test
mutates both image copies, both original runtime copies, both report
copies and both decoded observations (including pending need and call
arguments) and validates fail-closed exact correspondence. All substituted
buffers remain private in-memory data. Existing report-only routes and
other File modes do not acquire linked artifact authority.

Exact no-launch guarded tests, never all ignored tests:

```sh
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-file-buffer-model --lib -- o0::implicit_file_owner_threshold_link::full_effects::normal::exact_raw_file_buffer_runtime_correspondence_rejects_mutations_no_launch --exact --nocapture --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-file-buffer-model --lib -- o0::implicit_file_owner_threshold_link::full_effects::normal::exact_raw_file_linked_artifact_rejects_detached_and_changed_evidence_no_launch --exact --nocapture --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-file-buffer-model --test own_o0_file_buffer_model
```

Also rerun scalar and Vector shared runtime mutations and their normal
integration tests, original File threshold/full effects and old scalar/bulk
owner/threshold/Vector histories as exact no-host tests, strict default and
standalone/joint features, and formatting. Source-only before assigned lane.
