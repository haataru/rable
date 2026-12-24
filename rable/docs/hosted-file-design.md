# Hosted file capabilities

The safe Rust [host runtime](../compiler/rable-runtime/src/file.rs) contains a
regular-file capability prototype. It is not a language builtin, is not
linked into Rable executables, and is not a proof of native syscall behavior.

## Current Rust host behavior

- Input is a caller-selected UTF-8 byte path (1–4095 bytes, no embedded NUL).
  Paths are assumed to be trusted and in a stable namespace, not inputs to
  a confinement mechanism. A reader prechecks the final path is a regular
  file and rechecks the opened object. A writer atomically creates a new
  file and does not overwrite existing output. Final symlinks are rejected
  in a stable namespace. Intermediate components, working directory,
  concurrent rename, network-backed filesystems and platform naming rules
  remain the host's responsibility. The precheck is not a race-free sandbox.
- Read and write capabilities are separate, movable Rust owners, with
  private storage and no clone, raw descriptor, or raw pointer interface.
  Operations take bounded initialized slices (maximum 64 KiB); read
  stages data in fallible initialized scratch storage, replaces exactly the
  acknowledged prefix and leaves the suffix or entire destination unchanged
  on failure. Write observes a borrowed input during the synchronous call
  and retains no caller memory.
- A zero-length request issues no transfer. A nonzero read returning zero
  bytes reports current EOF, distinct from an empty request and an error.
  Positive counts may be short. A nonempty write returning zero is an
  explicit error. Host interruption is reported, not silently retried.
  Optional bounded write-all performs at most 64 attempts and reports the
  exact positively acknowledged prefix on failure or exhaustion.
- Creation can leave an empty destination if a subsequent metadata query or
  operation fails. Opening for writing does not imply transactional output.
  Sync is separate from write acceptance and does not promise directory
  durability. Rust's safe File drop cannot report close errors, so close
  consumes the owner but promises neither successful OS close nor durability.
- Blocking, host errors and external mutation are explicit environmental
  concerns; no totality claim follows from a bound on transfer count.

## Proposed freestanding ABI (not implemented)

Reuse the existing byte-buffer design: opaque process-local tokens in
private runtime slots, monotonically issued and never reused, with a
bounded live-file count and no public integer conversion. A file token
is a different typed resource from a buffer token. Keep descriptor values
inside the runtime, not in MIR scalar values. The native implementation
requires the same serialized, non-reentrant execution profile as the
[byte-buffer runtime](../compiler/rable-runtime/native/README.md).

The following are proposed System V LP64 interfaces. All arguments are
unsigned 64-bit words. Result is one signed 64-bit word. Names describe
proposed internal imports, not source calls. An admitted compiler operation
must establish its typed ownership and required buffer loan before lowering.

| Proposed symbol | Success and effect |
| --- | --- |
| rable_file_open_read(path_buf, start, n) | Fresh positive reader token. Copies the requested initialized path bytes into private NUL-terminated scratch storage after bounds, length, UTF-8 and NUL checks. Opens existing regular file only. |
| rable_file_create_new(path_buf, start, n) | Fresh positive writer token. Same path contract; existing destinations are rejected atomically. |
| rable_file_read(file, buf, start, n) | Requires reader and exclusive initialized range loan. With n=0, returns 65537 (empty request). Otherwise return 0 for EOF or k in 1..n, modifying only [start,start+k). Reject n>65536; stage the kernel read into private scratch. |
| rable_file_write(file, buf, start, n) | Requires writer and shared initialized range loan. n=0 returns 65537; otherwise return k in 1..n, recording that prefix of input as accepted by the host. A zero-progress nonempty transfer is an error. |
| rable_file_sync(file) | 0, explicit host durability request on writer. |
| rable_file_close(file) | 0 or a host close error; for a valid file owner the token is retired on either outcome. No retry on Linux after a close error. |

Proposed errors: -1 through -4095 represent host errno. Reserved runtime
codes -4096 downward represent typed token mismatch, bounds/transfer/quota
failure, invalid path, nonregular file, staging allocation failure, and
nonempty zero-progress write (assign stable discriminants before
implementation). No host count may exceed the requested length;
an impossible value is a host-contract error. For failed return from
read, no caller bytes change. A successful write acknowledges transfer,
not permanent storage. An error must not falsely label a prior successful
prefix as unwritten. Open reserves slot capacity before the syscall, and
any failed post-open validation closes the newly acquired private resource;
failed open publishes no live token. Distinguish invalid close token (no
owner existed) from an issued Linux close (valid owner retired irrevocably).
Do not conflate native close error reporting with the safe Rust host's
unobservable close status.

Neither source-provided addresses nor a general syscall interface are part
of this profile. Use the existing buffer token lookup, validate checked
start+n <= len, and stage transfers within runtime-private memory. Path
input is subject to the same rule; paths from command-line arguments would
require a separately specified startup argv copying operation. If stronger
path containment becomes a requirement, specify and implement it separately;
this proposal does not claim containment. No devices, sockets, inherited
arbitrary descriptors or network APIs are included in the initial profile.

## Source and verification integration

Extend typed MIR with a reader/writer owner kind and explicit operations
returning fallible values. Every file operation declares Io; staging
allocation, if chosen as an exposed effect, declares Alloc too. Open is
a conditional owner-producing transition, read/write preserve the existing
owner and honor its access mode, and close consumes it. Reject duplicate
owners, drops with active loans, wrong-mode operations, moves from consumed
places and missing cleanup on every CFG path. Reference semantics models
an environment responding with a nondeterministic allowed error or count;
it admits EOF only on a nonzero read and records acknowledged bytes,
not a promise about unrelated host state. Proof admission must cover all
responses.

For initial Vec integration, read into a reserved **initialized** byte-slice
and report k; the caller explicitly uses the prefix k. Capacity without
initialization is never exposed. A future append operation can reserve
first (OOM is independent), stage read bytes privately, then publish
initialized length only after success, with precise error and EOF
transitions. String requires full validated UTF-8; a single short read
may end within a multibyte scalar, so preserve undecoded tail bytes across
reads or verify the complete bounded buffer before constructing a String.
Do not declare encoding valid merely because the allocation succeeded.

Before source admission require corresponding independent memory/IO model
rules, checked translation and native ABI tests including missing file,
existing output, empty request and file, short transfer, interruption,
zero-progress write, partial progress on error, path/extent rejection and
ownership rejection. A native Rable program with actual input/output paths
and no C test-driver dependency is the next vertical-slice gate. Until then,
the host module only provides evidence about the safe Rust implementation.
