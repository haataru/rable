# First own O0 dynamic shared slice over a full backing owner

Source-only candidate from accepted private fixed shared-array model 436ff500.
No executable launch, public/default route, arbitrary pointer, external input,
mutable loan, child/subslice or partial window. The original slice formal is
`&[T]`, one hidden internal pointer word followed by the actual logical length
word. A single parameterless original root calls one total original helper,
with at least one source call; the helper returns either actual view length
or one original constant-index element, with the exact source-relative
precondition and adjacent proved Bounds. Multiple distinct/repeated owner
arrays of different nonzero lengths up to 64 may use the same slice formal.

The first source planner deliberately admits only full-owner initial direct
`BorrowSlice`, start=0 and length=owner extent. It retains the original
immutable `capture_range` start/end source locals, exact ordered/upper bound
predicate and adjacent proved `Fits` of checked u64 subtraction, then exact
source cap check for the original length actual. Both original values are
computed in the caller, including subtraction and carry rejection; the code
does not substitute a constant result. Before forming the ascending owner
address it checks actual start==0 and actual length==original extent, which
is a stricter, sufficient initial slice boundary. RDI receives that exact
owner address and RSI receives the actual captured runtime length. The
separate helper checks actual length <=64 and for a cell read verifies the
relative index < actual length before reading `[RDI+8*index]`. The incoming
RSI word is copied into the existing checked scratch comparison register;
no generic positive-address or arbitrary-pointer API is introduced.

The independent actual-data observer uses canonical ELF, exact source call
and root/leaf extent, exact decoded subtraction, guard/trap targets and
pointer+length order, each complete owner contents and relative cell/value,
whole caller-frame preservation, nonzero distinct callee-saved registers,
exact return destination, and full exit word. The independent source oracle
uses original logical `Value::Array` and `Value::SharedSlice`, original helper
interpreter and separately computed captured range/result chronology, not
machine addresses or emission metadata. Both original proof and emitted
actual bytes remain immutably bound. The previously accepted fixed shared
array has unchanged instructions and model behavior; only narrow private
helper visibility is shared. The existing original `shared_ref::validate`
whole stored source/alias gate runs unchanged.

The source-only tests exercise length results with different backing sizes,
negative signed cell returns across distinct/repeated full owners, wrong
actual pointer/relative branch and metadata perturbations, original-policy
valid partial and exclusive views rejected by this initial route. Empty
owners/views, direct partial windows, forwarded child views, arbitrary
indices, general helper graph, exclusive/writes, full original bound and
normal library feature remain separate future gates. Nothing is accepted
until guarded tests and both strict modes pass.