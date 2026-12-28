# Private four-object link boundary

The fixed path compiler fixture uses four independently selected objects:
fixed startup, fixed owned transport driver, isolated native runtime,
and one exact ordinary helper object built only from the resolved mini
compiler source and its checked proof. The helper builder exports only
the two selected prepare / word_at roots; other ordinary function
symbols must match its exact derived local closure. There is no
arbitrary source/object/path linker API.

The metadata fixture checks exact ET_REL imports/exports for every
object, links only its four private fixed names into a static
non-executable-stack ET_EXEC, and immediately makes the retained
original readable only (0400). All input objects remain byte-identical.
The output must name the same held inode with one link, private 0700
parent and unchanged bytes. No generated process is launched or
published. Separate in-memory negative clones change exact startup text and prepare-call displacement; both must refuse without changing the retained original.

The metadata captures every nonempty text function's exact name,
origin, address/extent and linkage; the complete linked function
inventory must match. Every external object import must correspond
to an actual direct linked E8 call with checked PC-relative
relocation, exact global callee and return address. The exact startup handoff return suffix binds the sole exit instruction PC. All function
bytes outside explicit nonoverlapping relocation fields must match
the original object. Internal relocation fields are counted and
excluded from this byte comparison, not asserted to be mechanically
proved; their actual decoded behavior, local graph calls, data
accesses and transport effects remain independent observer obligations.
Unsupported import shape or relocation type is inconclusive/refusal,
never fallback to generic codegen or host execution.

The returned metadata/image are only a test fixture boundary for
the same-image observer. Successful metadata validation alone
does not establish the compiler output, filesystem behavior,
runtime resource correctness or native admission. The no-launch test links the actual helper object and checks this boundary;
real file I/O and execution of the generated target are separate gates.

## Independent static decode catalog

The held image also supplies a separate x86-model static authenticator
with exact object-origin-tagged functions, cross-object call sites and
sole exit PC. It independently resolves every symbol and decodes each
bounded function's complete statically reachable direct-control-flow graph within its actual byte extent. Inline constant-pool/padding bytes outside that graph are excluded and counted; dispatch may only enter authenticated instruction starts. Every direct call
must target a known exact symbol start, and the cross-object subset
must equal the linked relocation inventory. Indirect control flow and
cross-origin tail transfers are refused. Same-origin tail transfers
are recorded for the CPU observer. Every decoded syscall must be
the sole startup exit or lie in an exact runtime function range; syscall
PCs are enumerated by actual instruction decode, not raw byte search.
A runtime-role table constrains eligible syscall numbers, but the
observer must also check the active runtime ancestry, exact
arguments, owner and descriptor lifecycle, and response. This catalog
does not by itself authorize an effect.

## Same-image model regression

The CPU starts at the retained ELF entry with bounded synthetic argv, then
continues at the actual driver call on the same registers, stack and memory.
It checks decoded runtime calls and the active syscall site, buffer identity
and retirement, preserved register bits and protected returns. It takes the
prepare result and every emitted word from fresh writes by the two actual
ordinary helpers. Only kernel replies are modeled. No compiler result, file
bytes, or output word may be supplied by an oracle in place of execution.

The fixed differential test uses three distinct sources computing 42,
malformed input, and an existing destination. It compares each complete
trace with the independently verified Rable source and checks no-clobber
behavior. The file names, programs, capacities, successful allocations,
transport domain and instruction bounds are limited. This model neither
runs a Linux process nor certifies arbitrary callers or a public compiler.
