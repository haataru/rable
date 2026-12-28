# Private typed resource source plan for own O0

The new immutable-plan entry `plan_typed_resource(&TypedResourceAbi)` retains
exactly the chosen existing Vector, Mutation, Text, TextAppend, Loan, or Pair
machine/byte preparation and its original `VerifiedSequenceModule`. The input
is not an arbitrary source/body, an independent canonical typed graph, or a
conversion to ordinary scalar MIR. No runtime, public route, object emission,
native admission or physical execution is changed.

Every stored op/exit (including unreachable code) rebinds the original
nominal shape/role and the independently prepared byte instruction. Values
are dense exact little-endian bytes of the declared packed shape, not padded
host structures or the ordinary pure MIR full-word representation. Literal
encoding and decoding must match. Equal stride never authorizes exchanging
nominal shape IDs. Fields use original declared index and exact byte range.
The selected observer's byte capacity is at most 64; reserve counts and read
ranges are checked against both the original shape and actual prepared machine
site. Actual initialized-prefix and whole-element alignment still need
unchanged runtime and independent observer evidence.

Reserve queries capacity before conditional growth; no-op does not ask an
allocator. Push prechecks enough whole-element space before any byte write;
no partial success or post-first-byte full recovery may be substituted. Pop
returns the complete old tail then shrinks one stride; Replace stages the
complete new value before reading the old and then committing all bytes.
None does not initialize its destination or mutate owner bytes. Impossible
literal replacement ranges remain original stored branches but cannot be
executed outside the selected machine emission order. Mutation site shapes,
roles, ranges and Some availability rebind to original machine metadata.

Text validation inspects exactly the original initialized U8 prefix, returning
0/1 and reclassifying the same owner to Text only on Ok; Err preserves raw
owner identity and bytes, and IntoBytes only changes flavor. Append is a
separate exact prepared operation, matching destination/source/result roles,
64-byte limit and replies; both complete validated prefixes and the same
source owner survive failure unchanged. No general raw string mutation.

Take/return origin and borrowed formal shape/role identity remain exact.
Machine calls retain source-order whole values or tokens. Lenders remain
logically suspended and physically vacant while holders are active; the
source Unit loan helper actually returns the original opaque token in RAX, or
pair tokens in RAX/RDX in original formal order, not an ordinary zero result.
All Call/LoanStart/Enter/Return/LoanEnd/Resume marker identities retain their
original source sites. Frame entry zeroes only owner/holder cells, not Copy
active bytes before assignment. Close ends exact formal loans or transfers
one exact returned owner, with all other owners already explicitly dropped.

Supplementary conservative role-state flow uses the original byte graph's
acyclic schedule, intersects definite initialization of Copy values and
requires incoming owner/loan liveness agreement. This does not replace the
source proof or independent complete allocation/history correspondences.
The machine schedule is precisely selected by the sealed adapter. Per-frame
`StageRequirements` gives distinct new/source and old/read complete-value
byte banks for future code emission; the adapter's small register-call/scratch
bank is NOT evidence that enough disjoint complete staging storage exists.
Any future emitter must provide/check that geometry separately and run the
original selected model gate against its exact image, including source
ownership, packed bytes, markers and allocation histories.
