# Private path-image decoded composition: proposed gate

Status: design, not an installed observer or an admitted executable. The
private transcript ledger `x86-model::path_image_transport` is separate from
the interpreter and has not run on a linked image. This design does not
introduce host file access.

## Exact image and execution identity

The builder retains the four independently reviewed object identities
(startup, driver, runtime, ordinary helpers), linked byte image and fixed
symbol/relocation provenance. The decoded gate receives immutable bytes and
the builder's bounded plan; it checks the actual defined symbol ranges,
actual instruction boundaries and actual direct branch/call targets, rather
than treating filenames, symbol spelling or unverified caller-provided
offsets as evidence. All reachable functions belong to the exact linked
closure; no dynamic function pointer/call, unsupported instruction, or
unknown range gains authority.

Factor the existing startup capture function internally to return its same
initialized Cpu and the checked PathPairStartObservation at the entered
handoff (actual return word, RSP, RDI frame address, RSI arity). Its old API
still returns only the observation. The private new route resumes that Cpu
in the checked driver and never restarts it or reconstructs its argument
frame. Driver returns to the actual sole startup successor, which supplies
the full 64-bit exit argument; no other exit site or early successful exit
is permitted. Synthetic argv has no embedded NUL or externally supplied
memory. Original argv and 80-byte frame stay unchanged, except for the
already checked startup stores. Use explicit bounded stack provenance and
actual call/return addresses, reject jumps out of the known ranges and
cross-role transitions other than exact direct relocation edges.

Use a separate private decode loop / opt-in watcher; no changes to old
profile syscall authority. Every instruction executes with existing Cpu
semantics, or is explicitly inconclusive. Never synthesize callback
returns, buffer descriptors, helper output words, exit values or state.

## Ownership / memory observer

Before each driver call to a runtime entry, capture the actual arguments,
return address, stack depth and current Buffer owner snapshot from exact
runtime descriptor state; after its return check actual return, live
mapping identity and initialized bytes. Map logical roles independently
to non-reused runtime tokens and synthetic mapping bases:

| Allocation order when reached | Capacity | Purpose |
| --- | ---: | --- |
| 1 | 32 | input path |
| 2 | 32 | output path |
| 3 | 64 | source prefix |
| 4 | 1 | distinct overflow probe |
| 5 | 312 | exact image |

Each successful allocation is one real modeled mmap of exact requested
extent, with exact owned descriptor; no fabricated pointer, hidden heap,
extra mapping or allocator response. Initial bytes are not evidence of
initialization by source. Independently count actual pushes/reads by role:
input/output path pushes equal captured frames byte-for-byte; strict
validation result and priority checked before first file effect; pair
validation compares exact live tokens. After successful EOF and consuming
reader close, read main length once, read each byte at ascending i exactly
once, compare actual scalar return to acquired prefix, observe packed stack
lanes and retire probe/main/input path before prepare. Output path stays
unchanged until create attempt; on successful writer publication retire it
before writing. Output pushes occur ascending after all 39 words, exact
little-endian staged bytes, length checked once. A successful completed
execution retires every mapping and file identity once; short schedule
stops immediately with the exact still-live set. Buffer release must not
replace a file close. Exact observed mutations (including same-value stores)
stay within their role's allowed descriptor row, initialized mapping extent
and private stack frames.

The first ordinary model uses successful bounded allocation responses;
separate allocation-refusal fixtures must explicitly model each reached
allocation failure and its exact cleanup/status142. Unsupported/protocol143
or resource budget exhaustion is inconclusive, never an ordinary successful
model row. Do not mix the independent transport ledger with fabrication of
these extra states.

## Raw model syscall dispatch

Only the exact runtime-role ancestor and authenticated syscall instruction
site may invoke its known modeled operation. For existing-reader acquisition,
reuse its descriptor/identity state machine. For writer creation use the
new ledger's separate create-new role. Paths are read from actual
initialized stack or map memory, with exact NUL and bounded length; raw
arguments must match the captured owners and current ledger phase.
Metadata output is restricted to the exact initialized private runtime
scratch extent (statx 256 bytes; statfs existing fixed UAPI layout).
Reject other descriptors, paths, flags, modes, syscalls, unexpected
reads/writes and leaked mapped/stack references. No arbitrary path,
filesystem, environment, or host syscall is performed.

For raw read, capture actual runtime caller's file and Buffer tokens, actual
fd/append pointer/request from registers, exact descriptor row, initialized
prefix and capacity; call ledger's read_request. Write only the modeled
reply bytes to the checked mapping at that exact offset; then actual code
must update its own initialized length and its helper result. The ledger's
read_return compares them. For raw writer write, capture actual stable
image token, live mapping, fd/offset/request and complete staged bytes;
the ledger's write_request compares the exact residual, returns its
scripted count, and write_return checks the helper's actual return and
unchanged bytes. No fake retry after zero/error, no other descriptor, no
actual filesystem access. Consume each close exactly once including
ordinary close error; missing reply stops before effect and before any
fabricated cleanup. Preserve private created-rejected fd identity without
publishing reader/writer token; its cleanup is separately audited.

## Pure callbacks: actual aggregate carrier

Prepare and word entry bodies are bound to the exact verified original
source graph and internal compiler-emitted aggregate closure. The driver
has no callback selector; capture every actual direct call's stack and
register arguments under SysV. For prepare, require one 8-word aligned
fresh output window plus flattened eight source words and used. Every
returned lane must be initialized by actual callback code, with exactly
the expected scalar zero sentinel; validate output pointer provenance,
lifetime, non-alias with input/prepared/staged/file/owner frame, and no
escaped reference. For each of the 39 outer accessor calls, require the
same immutable prepared eight words and next index, fresh initialized
4-word return window, exact sentinel and actual result. Account for
64-bit scratch writes including repeated clears made by driver; distinguish
zero initialization from actual callback-produced result. Ordinary
callbacks cannot access owned mappings, runtime descriptor state, startup
frame or syscalls. The exact prepare body itself invokes the frontend,
pack and emitter index zero; 39 outer calls do not mean 39 inner emissions.

The transcript retains all outer callback observations and exact staged
bytes; independently compare actual helper closure results to the existing
source-bound PathImage proof and MIR interpreter. File creation cannot
occur before successful complete preparation and all 39 actual accessor
returns. If prepare fails with an admitted compiler diagnostic, no accessor,
image owner, writer or output file may occur.

## Source-bound comparison (second independent oracle)

A private logic adapter accepts the exact VerifiedPathImage proof,
synthetic policy and authenticated decoded observation, not a caller's
pre-computed expected outcome. For valid argc3, project the policy to
ordinary PathImage Schedule: reader denial stages collapse only at the
abstract open result, and created-rejected reason collapses only at the
abstract create status. Re-interpret the exact retained source binding.
Separately compare startup classification and bounded path snapshot,
all read records (offset/request/probe/bytes/terminal), consumed and unused
counts, input prefix/offset-known state/retirement/close, all write records
(requested exact bytes/accepted prefix/reply/offset), create/created/live
owner/close/retirement, exact terminal and delivered prefix.

Actual prepared result equals source output words packed independently,
used, total and source diagnostic; compare each observed word's index,
bits, total and zero diagnostics with the source proof's exact 39
observations, including inactive zero words, and proposed active bytes.
A malformed reached schedule is inconclusive. Unused reply suffix remains
unobserved, not prevalidated as a hidden effect. Wrong arity is a separate
private startup case with no source computation or effects. Missing
created-rejected cleanup corresponds to abstract live Writer but an
actual unpublished WriterPrivate; do not erase this distinction. Source
compiler errors map direct; unexpected target/word failure is an
unadmitted proof/driver boundary, not a fabricated transport error.
The ledger remains a separate transcript check, not an admission token.

## Acceptance and negative corpus

One immutable linked image, two different valid runtime source programs
with equal arithmetic result but different bytes, independent grammar
oracle; compare exact emitted ELF bytes and output extent. Include source
syntax/unknown/duplicate/capacity/lexical errors with no create,
short input fragments, EOF at 64 then one-byte probe overflow, read/close
failure precedence, missing schedule at every reached stage, all 18
reader denial stages, existing destination, each created-rejected stage,
partial output progress at word boundaries (including header/code
boundary), zero/error plus consuming close error and missing close,
unused suffixes, wrong arity, invalid path and lexical same path.
Mutated image/relocation/symbol/call site, wrong raw pointer/fd/flags,
wrong initialized extent or bytes, changed prepared lane/index/sentinel,
inactive nonzero word, output push before full preflight, hidden buffer
mapping, wrong status/full exit, missing cleanup and extra effect reject.

Retain exact source/image/policy catalog and deterministic observations.
Use a bounded fuel and memory limit; report inconclusive rather than
dropping rows. No production public route and no host child until a
separate reviewed fixed-fixture physical gate authorizes execution.

