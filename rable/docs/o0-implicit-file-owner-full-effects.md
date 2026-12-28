# Private original FileBuffer: independent effect gate design

This design **does not claim implementation or accepted machine code**. The
separate threshold candidate is 2592bfea: deterministic global mmap limit and
existing abstract `FilePolicy`, fixed original one-byte File caller. Keep it
unchanged. The already accepted byte-only effect observer (9edc925c) is a
separate path and must not silently acquire filesystem authority.

## Fixed scope and proof authority

First gate: original Base, Payload, StrictNonUtf8 and RawNonUtf8 fixtures
from `implicit_file_owner_threshold::Case`. The optional Large fixture remains
threshold-only: its 1 MiB allocation exceeds the established independent
implicit-owner memory schedule bound (64 bytes). No capacity, source CFG,
call depth, proof, file capability, or instruction limit increase.

* Source proof is the original sealed `VerifiedFileBuffer`; only its exact
  supplied function, types, assertions, local IDs and allowed returns can
  authorize a model case. Original `check_file`, acyclicity, zero params,
  256 locals/blocks, 4096 stored operations, four byte owners and one file
  slot remain in force. Recheck `explore_closed_file(..., 65_536)` through
  `check_reference_observations` before any trace or emission.
* Source replay retains at most four independent Available/Denied allocation
  choices, one logical open, one one-byte read, one close; 256 source events,
  1024 source rows per original case, existing 4 MiB-equivalent trace units.
  The existing x86 implicit allocation policy uses the same fixed max64 and
  five concurrent mappings including the transient growth mapping. No
  substitution of a global threshold for independent choices.
* File policy accepts only the original fixture byte names (`a`, raw `ff`),
  never an OS pathname. Two logical open outcomes for valid raw path, one
  determinate invalid path outcome. `PathValid` is the separately checked
  UTF-8 application predicate, not a prerequisite for raw open.
* No generated execution, actual open/read/close, arbitrary input strings,
  resource admission constructor, public/default route, or runtime changes.
  Normal release assumption remains; unusual mmap/munmap failures outside
  the proof model are rejection/inconclusive, not extra ordinary results.

## Source trace (independent of machine emitter and x86 plan)

Add a separate child of `rable-semantics::byte_buffer_cfg` for File history
replay. Reuse its original `State::apply`, `file_open`, `open_target`,
`file_read`, `file_close`, `State::location`, `Frame::File(file_cfg::State)`
with the existing `FileFrame` implementation. Do not copy lowering recipes
or use already-emitted machine bytes to define expectations. Expose only
read-only private accessors from `file_cfg::State` to `FileFrame` buffer
snapshots/kinds and current `FileRef` snapshot/liveness (opaque identity,
path, logical offset, positive requests). No scalar handle is synthesized.

Replay exact response prefix:

```
Replies { allocations: Vec<Available|Denied>, open: Option<Opened|Denied>,
          read: Option<Data(u8)|Eof|Error>, close: Option<Closed|Error> }
```

At reservation probe, invoke existing `Unknown` response and distinguish
`Inconclusive(Reservation)` from ordinary completion. At open, probe
`OpenResponse::Unknown`; invalid raw path finishes deterministically with
error3 without consuming a host choice. At read/close, probe the corresponding
`Unknown` through the original transition. Only the exact specific existing
Inconclusive enum means missing response; compare full pre/post snapshot to
ensure the probe changed nothing. Any other fault/limit rejects. Never pad
a missing response with denial/EOF/error. Never accept unused responses at
ordinary return or future responses supplied after an earlier missing point.

Each original source event has exact `Location`, before/after `Snapshot`,
`Effect` and flow (`Next`, exact next block, typed return). Snapshot includes
all scalar cells (including uninitialized), byte-owner logical identity,
owner kind, capacity, initialized byte prefix, and separate file capability
liveness/lineage, path, logical offset/positive read count. Effect variants
are no host event, actual allocation requested+choice, logical open result
(path+Opened/Error1/Error3), read outcome/prefix/destination/request, close
status. Missing completion includes exact source location, expected response
kind and complete unchanged committed source snapshot. Missing close
retains its live file; it is not an implicit cleanup. Missing open is before
creating any source capability or OS role, not an ordinary `Err`.

Enumerate only required next-prefix branches. For ordinary valid open use
both outcomes, read all 256 data bytes plus EOF/error, close both statuses;
allocation branches independent. Count complete histories against
`FileExploration::normal_paths`, compare complete correlated FileNormalObservation
set exactly to the existing independent explorer. The initial proposed counts
for Base/Payload/RawNonUtf8 are 520 complete (1 path allocation denied,
1 open denied, 2 destination denial/close, 516 complete read+close) and
263 missing (alloc before path, open, dest alloc, dest-denial close, read,
258 read-result close prefixes). Strict invalid: 2 complete, 1 missing.
These are calculations, not measured evidence; reject if original model
differs. Large remains excluded. No silent sampling of a bounded history.

## Actual decoded machine observation, separate opt-in mode

Add a distinct `ImplicitFileOwner` call watch and reply schedule, leaving old
`CallWatch::ImplicitByteOwner` and `model_linux_file_elf` behavior intact.
Use existing x86 decoded instructions and `Cpu::file_syscall` for raw
openat/statx/fstatfs/read/close, and existing `file_io::Environment` to validate
raw bounded pathname, flags, expected descriptor roles, stat and filesystem
constraints. No new instructions or syscalls. This is observation of actual
linked compiler-owned runtime instructions, not an alternative runtime model
synthesizing outputs. The mode binds a single original source plan, exact
packet ranges, all exact E8 target symbols (file vs byte) from immutable
`FileEmission`, original runtime objects and retained same-image bytes.

The byte ownership portion uses the existing bounded independent allocation
memory mode. Add a scoped actual observation at `write_bulk_prefix` in that
opt-in mode only: the existing CPU file-read syscall writes transferred bytes
there directly, **not** through ordinary `Memory::write`. Record the exact
mapping address, offset, and actual transferred bytes before returning, not
an inferred source write. Other memory/old observers and zero/error read
behavior unchanged. If this path cannot be observed without extending the
old mode, explicitly add a File-specific packet policy (same bound) rather
than inventing events. All writes/alloc/release events remain ordered and
bounded; assert peer mappings preserved.

At entry/call/return, enforce exact startup/main frame and alignment, all
saved registers, actual direct E8 and full source/call word roles, caller
return address, correct original RBP local words and scratch capture.
Byte owner handles positive, File token high bit and nonzero serial only;
track one fresh actual runtime token, paired with the one logical FileRef
and live readable descriptor. Observations must distinguish initial
uninitialized File slot from retired zero. Source error local written only
on error arm; successful open commits token only in the File slot. Pending
File open/read/close remains distinct from internal raw kernel descriptor
operations. Permit raw file syscalls only while the matching File runtime
call is active, not from caller or byte allocator. Permit map/release only in
matching existing byte runtime operations. Capture complete actual raw
runtime return value and its immediate saved stack word.

File call / actual raw boundary:

| Original packet / runtime | Actual guest behavior to compare |
| --- | --- |
| `PathValid` | zero sentinel false without call; otherwise exact live path owner token; actual bool from exact initialized bytes, no raw syscall |
| `TryOpenReadonly` | empty sentinel error3 without call; malformed nonempty raw path returns3 without raw syscall; valid path actual readonly openat stage chain in old model; source `Opened` from actual tagged handle, source `Error1` only actual modeled host denial |
| `FileReadInto` | exact existing File token, exact destination owner, request1; kernel actual live readable descriptor and actual mapping pointer at initialized prefix end, no writes on EOF/error, data writes exactly one byte and advances actual recorded initialized length |
| `FileClose` | exact existing File token, actual readable descriptor close (not open-internal probe/directory closes); both ordinary statuses retire File token and clear original local; no read/close/owner repetition |

For missing open intercept **before first actual raw probe openat**; check
actual C string/model args (old validation, read-only) and no descriptor
acquired, no committed state change. Missing read intercept before actual
raw read with exact live descriptor/destination/count; no bytes written,
no file request consumed. Missing close intercept before actual raw readable
close from the source close call; keep live descriptor and source File token.
Internal raw cleanup closes during `OpenReadonly` never consume the source
close response. Byte allocation missing already intercepts before raw mmap.
The existing FileEnvironment has mandatory policy fields: placeholder
values for an absent reply can exist only after static construction if all
of these hooks stop before use; they must never produce a returned result.
Provide exact typed missing marker and pending call/descriptor snapshot,
never interpreting an arbitrary model error as missing. For all completed
prefixes retain chronological descriptor acquisition, release and success;
compare per source packet to an independent expected phase/role catalog and
normal final no live mapping/descriptor. On missing no assertion that all
resources are cleaned: source must remain unchanged, actual live roles and
owner bytes correspond to the prefix. Old `Environment::finish` still
required for normal exit only.

Logical open Denied is one source outcome. For actual machine validation
expand its one source row into all 18 existing `OpenFailure` stage policies
(not 18 new source histories). Check actual raw acquired role sequence,
release exactly once with correct status (only designated stage failure;
other cleanup successful). On Opened, expected exact acquisitions
Probe, Directory, Readable then releases Directory, Probe; on source close
release Readable with success according to response. At denied open final
roles all retired, even if an internal close failed. For stage-specific
failure cleanup order compare only if explicitly specified by original
runtime contract/model; never claim it from final no-live count.

The source logical file offset is a reference property. The existing actual
FileReadObservation `offset` refers to **destination buffer offset**, not
host file offset. Compare the actual positive-request count and read response,
not falsely report a physical file-position register trace. For one request,
source logical data progress/EOF/error is checked by reference; runtime's
remaining descriptor role and exact bytes validate the implemented effect.

## Comparison and acceptance order

1. Source replay relation/count and prefix validation first, independent of
   machine and new adapter. Source-only test for exact missing open/read/close,
   denied cleanup, path proof and unused suffix rejection.
2. Separate opt-in decoded File history unit tests exercise file snapshot,
   actual bounded memory writes, typed pending syscall, and old policy
   isolation; no widening old modes. Exact original proof and emitted
   relocated caller bytes bound before every observation.
3. Full codegen adapter maps original source packet+call-site (including
   byte calls reused unchanged) to actual E8, original File token/owner words
   and source local roles. Compare exact source states, ordered actual
   allocation/write/release/descriptor effects, actual call counts and full
   return words; reject any nonmatching site, target, arg, result, phase or
   storage event. Compare full normal source relation, not low exit byte.
4. Check all source complete/missing paths and stage expansions on the same
   nonexecutable retained original ET_REL linked image per fixed fixture;
   record counts separately: logical complete, logical missing, additional
   actual stage expansions. No extra physical test authorized by model.
5. Actual observation mutation negatives: same low result but high bits;
   swapped byte-owner/File token; wrong source E8 site; write byte/offset or
   write for EOF/error; alias mapping; fabricated descriptor cleanup after
   missing close; wrong role/status/phase/duplicate release; wrong incomplete
   marker; unused reply tail. Signed exact branch and unchanged legacy
   semantics/x86/default suite, strict/fmt. No public admission.
