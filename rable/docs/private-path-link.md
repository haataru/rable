# Private four-object link boundary (source only)

The future decoded path compiler uses four independently selected objects:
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
the future same-image observer. Successful metadata validation alone
does not establish the compiler output, filesystem behavior,
runtime resource correctness or native admission. This source
depends on the exact separate helper object builder and is not
compiled/linked yet.
