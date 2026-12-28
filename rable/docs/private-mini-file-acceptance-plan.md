# Fixed private mini compiler file acceptance plan

This is source-only acceptance preparation. No compiler image or emitted
ELF is executed here. The actual joined path model must pass before an
independent physical acceptance can be considered.

The exact finite catalog is:

| Case | Source file contents | Compiler status | Target full RDI / low byte |
|---|---|---:|---|
| literal | return 42; | 0 | 42 / 42 |
| product | return 6*7; | 0 | 42 / 42 |
| binding | let a=7;return a*6; | 0 | 42 / 42 |
| wrap | return 0-1; | 0 | 18446744073709551615 / 255 |
| malformed | return a; | 2 | no file |
| existing | return 1+2*3; | 135 | existing sentinel unchanged |

Every path is a fixed relative ASCII name below 32 bytes, drawn from a
closed enum. The first three successful target programs have the same
mathematical result but different machine instruction streams. The
existing output contains a fixed non-ELF sentinel created before the
compiler is allowed to create the output. It is never executed.

## Required acceptance sequence

1. Obtain the actual compiler image only from the sealed private path
   linker. Hold its original read-only file descriptor, metadata (device,
   inode, owner, mode, size, link count), and bytes. Use the same image
   for all scenarios; no re-link or substitution. The image must remain
   mode 0400 through model preflight.
2. On these exact source and path bytes, invoke the joined machine model
   with complete regular-file read schedules (at most 16 bytes, then EOF),
   successful reader/owner cleanup, successful write schedules of eight
   bytes with exact final close, or the modeled existing-output rejection.
   Independently compare every operation and actual prepared/word callback
   to the exact ProjectPathImage proof. Match exact full compiler status,
   absence or presence of output, exact written bytes, and retirement.
   The malformed path has no create; the existing path creates nothing
   and writes nothing. No model failure, incomplete history, unsupported
   instruction or inconsistent metadata is a physical admission.
3. Independently compare every successful modeled target byte with the
   fixed fixture oracle and decode its actual ELF in the existing bounded
   target machine model. Compare full RDI and low status byte separately.
   Also compare the generated snapshot in the existing-output case
   before its create-new rejection, but that case has no target file.
4. Only a separate, explicitly authorized physical gate may execute the
   original compiler, after checking its retained inode and bytes again.
   A closed token must be constructible only after steps 1–3, for the full
   fixed catalog. The child invocation is fixed: same compiler image,
   private cwd, exactly two relative names from the closed enum. No
   arbitrary source, argument, path, environment, public build or fallback.
   Use an owner-only private temp directory, no symlinks, create-new input
   and sentinel files, immutable input mode 0400, sentinel mode 0600.
   Retain each opened file and check identity/bytes before and after each
   child. No unrelated files or output overwrite.
5. The future child wrapper must enforce a short deadline (for example
   five seconds), bounded CPU, address space and file size, no core dump,
   null stdin and bounded or discarded stdout/stderr. Do not retry a
   failed case by weakening the gate. On timeout kill and wait for that
   child, then fail. Verify the compiler's original bytes, mode and inode
   after each child; never execute a replacement. No arbitrary shell.
6. A successful compiler run must create a regular, single-link,
   non-executable mode-0600 file in the exact private directory. Open it
   read-only with no-follow, compare device/inode/owner/mode/extent and
   actual bytes to the model's fully written bytes and independent oracle.
   Decode the actual file's target bytes again, then freeze the same
   held inode to mode 0400. The output verifier returns only a data token,
   without executable permission or a generic path. The malformed case
   requires absence, and the existing case requires the original held
   sentinel inode/bytes unchanged.
7. Actual execution of any fixed successful target is a separate later
   approval, never implied by the compiler acceptance. Immediately before
   any such fixed launch, check the exact frozen held target and decoded
   result again; permit only that inode via a private sealed method, and
   use the same bounded child rules. Compare low Linux status, never claim
   full u64 arithmetic through process exit. Do not execute malformed,
   preexisting, partially written, mismatched or user-provided files.

The current module implements the closed fixture data, independent
expected bytes, target model comparison, private file staging and
identity/byte postcondition checks only. Its tests synthesize oracle data
for purely mathematical comparisons or simulate failure postconditions
for the checker; those are not physical compiler acceptance claims.
There is no child process launch API, no executable chmod and no
unsealed linker path. The actual path model/comparator and the original
linker-held image remain a distinct integration gate.

The joined no-launch preflight constructor consumes the original four-object
linker-held image and runs the six cases in order, with exactly the fixed
source/path strings, complete 16-byte-or-short reads, EOF, and complete
eight-byte write acknowledgments only on the four success cases. It compares
the entire observed transport against the verified original project, checks
all ordinary callbacks, buffer/reader/writer retirement and full compiler
status, then decodes and independently checks the exact proposed and
delivered bytes. It retains the compiler and all distinct successful targets
as data, including the separately checked but never delivered existing-case
snapshot. The token can be produced only by this constructor; it provides no
path, executable permission or launch API. The following machine gate test is
model-only: `private_fixed_mini_file_all_cases_same_image_preflight_no_launch`.

The private physical harness is separately ignored and additionally requires
explicit opt-in; it is not part of ordinary tests or CI. It has not been run
by this source-only stage. All six cases must first succeed in the actual
machine preflight on the same retained compiler. The original linked inode
is checked against its baseline owner, device, inode, full mode, link count,
extent and bytes, and reopening its private name uses no-follow. The temporary
work directory is separately held by descriptor; its identity, all source
inodes, the existing sentinel, completed target data tokens and exact
inventory are checked before and after each child. Only the original compiler
is temporarily mode 0500 on the retained descriptor, exec uses that descriptor
rather than a fresh executable pathname, and child cwd uses the held directory
fd. The child has null IO, empty environment, private umask, CPU/address
space/file size/core limits and a five-second wait deadline. On failure it is
not retried with weaker limits; its original mode is restored to 0400. No
output is executable during this compiler-only acceptance.
The canonical model schedule and exact physical output/status postconditions
must not be described as a measurement of the actual kernel transfer schedule.

A separate source-only target smoke is prepared but has not been run. The
private tiny-target decoder validates the exact original ELF layout and fixed
instruction-cell grammar, including initialized local slots and bounded
operand stack; it observes actual decoded instructions and full exit word.
The generic scalar model remains unchanged. The ordinary data-only target
postcondition still requires exact compiler-produced bytes, the independent
source-specific oracle and the decoded full and low-byte statuses.

The target smoke test is separately ignored and requires distinct explicit
opt-ins for both the six compiler processes and the four target processes.
It must complete all six compiler cases in the same held directory before
any target launch, retaining the original four successful output inodes. The
malformed and existing-output cases cannot become executable. The four
successful data tokens are rechecked against the retained compiler model,
independent oracle, exact full/low-byte observations and directory inventory
before and after each bounded smoke. Each temporarily enables only mode 0500
on the retained read-only descriptor, launches the same inode with no user
arguments and held cwd, enforces CPU/address-space/file/core limits and a
five-second deadline, requires empty stdout/stderr and the expected physical
normal exit byte, then restores mode 0400. No new target image, fallback or
retry is admitted. Fixed expected physical statuses are 42, 42, 42, 255; the
last still has full modeled exit word u64::MAX. This does not claim that
Linux exposes that full word, general source admission or self-hosting.
