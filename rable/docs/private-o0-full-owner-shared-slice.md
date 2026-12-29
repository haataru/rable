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

## Combined ordinary-library candidate acceptance

This merge retains the independently model-checked original parents:
4fa2f335 (explicit ordinary NominalSumCopy and FixedSharedArray) and
96da4f0c (private dynamic full-owner shared slice). Both passed their
separate guarded model/legacy/strict checks. This combined tree has not
yet been built, checked by CI, or executed. The slice emitter and its
dynamic-only assembler capability remain test-only; the ordinary and
typed-effect feature gates from 4fa2f335 are unchanged.

Run the following inside the assigned existing guarded build lane, from
the rable workspace. Check the exact merged commit and clean tree before
starting. No ignored/native-process test is requested.

```sh
cargo +1.100.1 test --locked -p rable-codegen --no-default-features --features own-o0-experimental --test own_o0_feature -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --no-default-features --features own-o0-experimental --test own_o0_experimental_object -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --no-default-features --features own-o0-effects-experimental --test own_o0_effect_object -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::sum_copy:: -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::fixed_shared_array:: -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::shared_slice:: -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::copy_ -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::dynamic_copy_fixed_smoke::fixed_dynamic_copy_complete_retained_data_preflight_no_launch -- --exact --test-threads=1
cargo +1.100.1 test --locked -p rable-semantics --lib -- --test-threads=1
cargo +1.100.1 test --locked --manifest-path ../x86-model/Cargo.toml --lib --test elf --test file_environment -- --test-threads=1
cargo +1.100.1 fmt --all -- --check
cargo +1.100.1 fmt --manifest-path ../x86-model/Cargo.toml --all -- --check
cargo +1.100.1 clippy --locked -p rable-codegen --all-targets --no-default-features -- -D warnings
cargo +1.100.1 clippy --locked -p rable-codegen --all-targets --no-default-features --features own-o0-experimental -- -D warnings
cargo +1.100.1 clippy --locked -p rable-codegen --all-targets --no-default-features --features own-o0-effects-experimental -- -D warnings
cargo +1.100.1 clippy --manifest-path ../x86-model/Cargo.toml --locked --workspace --all-targets -- -D warnings
cargo +1.100.1 check --locked --release -p rable-codegen --lib --no-default-features --features own-o0-experimental
```

Require nonzero selected counts for each route: five ordinary integrations,
three selected-object integrations, two typed-effect integrations, three
nominal-sum, three fixed-array and three dynamic-slice unit tests. Also
require the prior Copy, semantics, and independent x86-model regressions.
The existing ignored fixed-process smoke must remain ignored. No
normal-library dynamic-slice route, native launch or Cranelift switch is
claimed by these checks.

## Fold/Stream common integration

This subsequent candidate joins the complete accepted 1e202c8e ordinary
and private slice tree to f8f02180 (accepted Fold/Report and Stream13).
Keep every prior exact ordinary regression above, including the three
private dynamic-slice tests. The only overlap resolved in code is the
module registry and semantics re-export registry: all old stream modules
and implicit-file exports remain enabled as before. No exclusive-array
mutation candidate is included.

In the next assigned guarded lane, use the commands above and also run
the following existing model-only regressions. Do not select ignored
process tests; this integration does not authorize an ELF launch.

```sh
cargo +1.100.1 test --locked -p rable-codegen --lib o0::file_fold_ -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::stream_ -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::implicit_file_owner -- --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::implicit_byte_owner -- --test-threads=1
```

Confirm the exact retained original Fold/Report complete corpus and
Stream13 full linked corpus executed within these selected tests. Keep
the previous scalar/bulk stream source and machine corpus checks as well.
There is no new default route, feature widening, native claim, or CI
acceptance from this merge alone.
