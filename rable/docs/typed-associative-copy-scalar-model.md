# Typed associative Copy-scalar owner model

This model is an independent next step beyond the public closed
`HashMap<u64,u64>` profile. It does **not** yet admit generic HashMap source,
change its native compiler or runtime, add a new capacity tier, or implement
non-Copy keys/values. It uses the existing mathematical `dynamic_map_reference`
store; there is no target allocation, pointer, backend emission or host run.
The capacity horizon and response semantics of that logical store remain
unchanged. The private 256-slot machine work is independent.

## Exact type witness and representation

The first domain is the four built-in Copy scalars `bool`, `u8`, `i16`,
`u64`. A `CollectionType` is either `Map { key, value }` with exact scalar
kinds or `Set { key }`. It is not keyed by width, byte pattern, displayed
name, allocation address, or a mutable place. The constructor from resolved
MIR `Ty` deliberately rejects all other types, including both nominal
records with identical fields/size, references, arrays, sums, Unit and
other integer widths. The corresponding typed `Scalar` derives its type
from its variant; conversion from existing MIR Copy values rejects all
unsupported shapes rather than reinterpreting a record as a word. When
nominal Copy keys are later admitted, their exact canonical declaration
and instantiated fields must extend this witness, not a byte-width alias.

Each admitted value is encoded as one canonical u64 word:

| Kind | Canonical word | Rejected raw representations |
| --- | --- | --- |
| bool | 0=false, 1=true | any word >1 |
| u8 | 0..255 | upper bits nonzero |
| i16 | 16-bit two's-complement bit pattern, upper 48 bits zero | sign-extended aliases and all >65535 |
| u64 | exact full-width word | none |

For example, `i16(-1)` encodes 65535, never `u64::MAX`. A typed
`u64(65535)` has the same bits but not the same type identity. A typed
`bool(true)` and `u8(1)` also do not compare or substitute. Zero is a valid
key and payload for every type, not an absence sentinel. Occupancy remains
an independent initialized tag. Every vacant stale field is decoded and
checked canonical as part of the full snapshot, but never returned by lookup.

The first hash is the exact canonical key word; existing Store placement
uses `hash(key) % capacity` plus the original cyclic vacant probe and full
existing-key scan. For a fixed kind the encode/decode functions are inverse
on the canonical domain: bool is a two-element bijection, u8 and i16 encode
exactly their bit widths, u64 is the identity. Therefore typed equality is
exact canonical-word equality within that kind. Reflexivity, symmetry,
transitivity and `eq(a,b) => hash(a)==hash(b)` follow from equality of
canonical scalar values and the deterministic encoding; there is no custom
`Eq`/`Hash` trait callback or assumed law. The raw engine currently keeps the canonical key word as equality identity; a future non-injective hash must be separate from that identity, never replace the stored key word with a fingerprint. The hash modulo may collide and
is not an identity predicate. Tests exhaust every bool/u8/i16 bit pattern,
compare u64 boundary representatives, and reject noncanonical words as well
as same-word cross-kind comparisons. This is elementary model evidence, not
an SMT or dependent-kernel theorem for arbitrary user traits.

## Ownership and transactional state

The typed reference wraps one existing raw `Store` (private), with a
separate immutable witness for each minted owner identity. It checks that
witness IDs cover exactly the raw owner frontier; the witness survives moves,
rehash, loans and retirement. A move changes the owner place, not its type;
creating a different collection after drop mints a fresh identity and never
reuses the old witness. The active/raw owner instance and backing identities,
loan scope, transaction scratch and cursor authority remain those of the
existing reference. Typed input is checked before invoking a raw mutation;
raw transaction failure leaves the old state and witness namespace unchanged.
There is no API to install raw bits, retag a live owner, forge a witness from
a copied observation or manufacture an active cursor. A shared holder cannot
write even if the operation would be idempotent, and the direct lender is
suspended for the existing conservative scoped loan duration. An exclusive
holder may mutate using the same exact type witness. Typed cursor output is
bound to the actual raw loan/store identity and revision and carries typed
key/value (or set key) only. Foreign stores, ended/reused loans and moved or
retired owners cannot resurrect a cursor.

Map lookup returns `Option<Scalar>` with the exact value kind. Put reports
inserted slot, replacement's full old typed value, or full and original
unconsumed typed key/value. Remove returns the old typed value only on
membership. Rehash is the existing raw transaction: no-op consumes no
response, denied growth retains all initialized slots and identities,
successful growth preserves type/owner while minting and retiring precisely
one backing. The typed snapshot decodes every physical slot and reports
logical cardinality, exact type witness, owner/backing/revision, loans and
retirements; it is an observation only. The raw logical model still uses
its existing 17-byte arithmetic and configurable slot horizon; this model
makes **no** target byte-extent, allocation or capacity-tier promise.

`HashSet<K>` is the same store and same key witness with an inaccessible
neutral zero value lane. It cannot be used as a map; no neutral value is
returned or exposed in typed observations or cursors. Duplicate insertion
returns `AlreadyPresent` and preserves the exact old snapshot (including
revision); it checks write authority before lookup, rather than delegating
to the map's replacing put. New insert/remove/grow use the same raw map
engine, preserving collisions, failure and ownership. No second placement,
rehash or allocator implementation is introduced.

## Test and migration gates

The separate tests exercise every pair of the four key/value shapes and all
three-response combinations (128 bounded histories) against an independent
Rust `BTreeMap<Scalar,Scalar>` logical oracle and modular-distance physical
slot oracle. They compare initialized stale lanes, values, occupancy,
replacement/absence/full, successful/denied rehash, revision, owner identity,
loan iteration and retirement. Additional tests cover exact MIR-kind
admission and nominal/same-width negatives; cross-kind mutation rollback;
independent peers and moved type witnesses; duplicate set insertion,
set/map API exclusion, shared-idempotent write rejection and stale/foreign
cursor authority. No target code or public profile is involved.

A subsequent source/backend phase should proceed in this order:

1. Introduce a sealed `MapTypeId` catalog in the existing heap-map source
   graph, with exact resolved key/value Copy kind (and future canonical
   nominal shape identity), not an inferred byte width. Owner locals and
   move/loan edges bind that ID. Result locals retain exact `V` shape for
   typed lookup/replace; reserve/status roles stay separate. Source literals
   and result projections must be checked at their exact types and reject
   unsupported kinds; no fallback to the current u64 profile. Keep capacity
   tier selection/limits orthogonal to type admission.
2. Extend the finite proof and independent reference replay to typed value
   transitions and all current complete/short allocation schedules. Bind
   proof to exact source, type catalog and tier. Show encoded Eq/Hash law
   for each admitted kind and prove typed owner transfers/peer preservation,
   exact results and inactive canonical slots. Refuted, unknown or missing
   evidence must reject; never recode a type mismatch as full/absent/OOM.
3. Reuse the current 24-byte aligned tag/key/value native slot layout only
   when each admitted scalar word is established canonical and full-width;
   require checked `capacity*24`/offset bounds separately from the logical
   17-byte arithmetic. The existing u64 runtime may operate on these exact
   words but type witness must remain attached to owner roles and the sealed
   proof/image, never guessed from equal size. Decoder and independent byte
   reference must observe the exact type role plus all words (including
   old typed payload, stale lanes, rehash, peer identities). Validate
   bool/u8/i16 high bits at every admitted boundary and preserve canonical
   signed bit pattern, not sign-extension aliases. Build isolated model-only
   fixed examples before any exact physical acceptance. No arbitrary
   callback or non-Copy drop path is introduced.
4. Extend `HashSet<K>` as a facade over the same sealed map/storage/owner
   graph, with neutral hidden value and duplicate-idempotent semantics;
   do not duplicate runtime or permit caller control over the neutral lane.
   Borrowed iteration and the eventual value-only mutable iterator need
   their own explicit lifetime/MIR proof. Aggregate/nominal keys are a later
   separate phase: compare exact canonical fields (not padding), prove a
   deterministic field-based hash consistent with equality, bind the exact
   declaration/instantiation and reject unsupported/owning fields. Never
   promote user-defined Eq/Hash methods merely on a trait declaration.

Current public `--profile heap-map`, its source graph, proof, native ABI and
admission checks remain unchanged by this model. Typed-map source/native
claims are conditional on the later explicit gates above.
