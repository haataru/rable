# Proposed typed owner-transfer teaching modules

These are **inactive proof-only source drafts** for
[the direct owner-transfer design](../../../docs/owned-sequence-owner-transfer-design.md).
They use immutable by-value Vec formals, explicit local moves, direct
owner actuals and fresh typed owner result bindings. Each owning result
has the two exact proposed clauses: one identity relation and one finite
capacity/complete-prefix relation. The closed main still returns only an
ordinary copy. No borrowed formal, implicit drop, owner in a copy value,
stored wrapper, native ABI, host allocation or actual source admission
is implied.

## Two closed programs

[record_transfer.rb.txt](record_transfer.rb.txt) uses the concrete type
Sample<i16,const 2>, four initialized scalar leaves. The fresh_sample
helper creates a fresh Vec identity even on denial. Its exact state is
capacity zero with empty prefix or capacity two with precisely the given
record. The append helper takes the unique original descriptor, moves its
immutable formal into a mutable owning local, tries one push without any
implicit grow, and returns it. Its declared origin is the captured
input identity; its declared state is the same capacity and either the
complete old prefix or that prefix with one exact appended item.
The relay helper forwards that original owner into a nested append call
and returns the same descriptor under its own exact state/origin clauses.
No old input binding remains usable after the take.

Main creates an independent Vec<u16> peer, keeps its exact state while the
returned Sample descriptor changes owner bindings through both helpers,
observes the peer's original logical length, pops the returned Sample
and explicitly drops both live owners. On the available fresh reserve
the second initialized record (tick 9, reading 32767, tags [255,0])
is the exact pop result; on denial the fresh empty sequence stays empty
and None returns the literal Sample(0,0,[0,0]). The peer's genuine
reserve response is independent: all four two-choice schedules are
modeled. Peak two live logical owners and depth three including main;
the nested transfers themselves mint no new identity.

[scalar_transfer.rb.txt](scalar_transfer.rb.txt) creates a distinct
zero-capacity Vec<[u8;0]> marker and an older Vec<i16>. The older
owner may contain the exact signed minimum or be empty. replace_fresh
takes and retires it, then mints a different owner. Its exact fresh
relation again permits an empty zero-capacity result on denial, or
capacity one and the one specified scalar on available growth.
Main creates another distinct empty left owner, takes both left and
fresh into retain_right; this helper explicitly drops left and returns
exactly the captured right identity with the original complete contents
and capacity. The zero-width marker remains a peer across those calls;
a unit helper takes and explicitly retires it. The final initialized pop
returns 32767 on available replacement growth or None gives -1 on denial.
The older owner's growth is independent, so this second program also
has four schedules. Peak three distinct live owners, never the sum of
transferred and caller bindings, and depth two. All four identities
minted in each schedule are retired.

The records and signed extrema are ordinary initialized copy values;
the ghost prefix operators describe complete logical snapshots, not
physical memory or a first-class sequence value. A captured owner
snapshot is immutable contract data, not a second live owner. The
complete prefix relation is checked on actual return behavior, not an
assumption that a helper succeeded.

## Independent finite data expectations

[transfer_oracle.py](transfer_oracle.py) adds exact ordinary take/return
transitions to the earlier independent pure
[conditional sequence model](../owned-sequence-pop-replace/pop_replace_oracle.py).
Every Take captures its source snapshot and relocates its sole descriptor
to the callee parameter. A Fresh return has an identity newly minted
during the current activation, distinct from all taken input IDs; a
same-owner return retains the exact captured input identity. All complete
capacity/prefix alternatives are checked against the actual ordinary
return value. The oracle enumerates both reserve responses per actual
request, checks the exact correlated root result, independent suspended
peers, full initialized frames, identity and retirement, and produces
eight complete schedules and 176 owner/boundary steps.

The checked-in [reference.trace](reference.trace) extends the previous
[copy-helper trace](../owned-sequence-copy-helpers/README.md). Activations
begin at zero for main, and owner identities normalize by creation order
starting at one. Owners are named activation.function.local. Enter and
Return record exact captured actuals as
callerActivation.function:[copy(typed-value);take(caller-owner-snapshot)].
Root has -:[]. A Take's argument snapshot preserves the original
caller-local identity, capacity and complete prefix, while its live
descriptor now resides under the callee parameter's name. Every event
records current and suspended live owners sorted by qualified name.

An owner Return row is the pre-transfer observation, with the result as
owner(callee-qualified-snapshot) and the returned descriptor still live
in that one callee binding. Its owner-specific Resume row records the
new caller destination, callee activation and owner(caller-qualified-snapshot)
with exactly the same identity, type, capacity and prefix, never both
bindings. The ordinary copy and unit Return events retain their previous
forms; redundant call and nonowner resume/local-copy bookkeeping is not
included. No take, move, return or resume consumes a reserve choice.

To regenerate/check the pure data trace:

~~~sh
python3 rable/tests/spec/owned-sequence-owner-transfer/transfer_oracle.py \
    rable/tests/spec/owned-sequence-owner-transfer/reference.trace --check
~~~

This is specification and expected-data evidence until the actual owner
signature/contract lowerer, structural checker and finite module
proof/reference consumers are checked. The finite relation is only for
these actual closed paths, not a universal proof about arbitrary helper
inputs. For example, an otherwise well-typed helper that declares the
correct identity but a false complete prefix must still be refused even
if the final main result happens to satisfy its own contract. Do not
put this staged source in verification CI or claim a native allocator
or executable artifact.
