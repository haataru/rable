# Associative collections and iteration: staged model

Rable already has [`BoundedMap<T,N>`](../library/bounded_map.rb) with a dense
unique prefix of up to eight keys and Copy values. It supports stable remove,
replacement and capacity-limited insertion; it is not a dynamic hash map.
This separate candidate [`HashMapModel`](../library/hash_map_model.rb) starts
with exact `u64` keys and `u64` Copy values, four initialized inline backing
slots and a logical capacity from zero to four. It has no heap allocator,
clock, actual I/O, native admission or host callbacks. The source contracts and 540-history pure MIR oracle pass in the isolated
model candidate; this is not native or heap evidence.

## Model contract

- Occupancy words are exactly 0 or 1; cells beyond logical capacity are
  vacant; all occupied keys are unique. Stale vacant fields are initialized
  but never interpreted as an entry. Zero and `u64::MAX` are valid keys and
  values, never sentinels. An absent result has a separate Boolean or tag.
- `hash_get` scans the full logical table. `hash_put` replaces an existing
  key even in a full table; if new, it begins at `key % cap` and searches
  the exact cyclic first-free order, without modulo by zero. The inserted
  result carries an exact quotient/remainder witness (no division/remainder
  in specification syntax). No free slot
  returns status 2 and preserves all fields. Replacement returns the exact
  previous value and changes only the selected value; new insertion changes
  only the selected slot. `hash_remove` clears occupancy, returns the old
  value iff found, and preserves every other slot, including stale fields.
- Full scan lookup is deliberate: deletion does not require tombstones and
  cannot hide a collided key. This is a linear-time baseline, not a
  performance claim for a production `HashMap`.
- `hash_grow` checks strictly increasing capacity first (max four), then an
  explicit modeled allocation response. On either invalid capacity or
  denied allocation, all old fields are retained. For an available valid
  growth, rebuild on a separate empty table using the new modulus; insert
  each old occupied entry in old slot order. Strict growth within four slots
  means old slot 3 is vacant; the verified source makes the remaining three
  possible fresh insertions explicit rather than using nested quantified
  loop invariants. The proved obligations are that
  every insertion has fresh capacity and no duplicate, the result has unique
  initialized entries, and there is exact bidirectional key/value relation
  with the previous map. No entry may disappear, duplicate or change value.
  No physical allocation, pointer, move or drop is modeled by this operation.
- `hash_next` is pure snapshot iteration by increasing occupied slot index.
  An item carries the exact key/value and strictly advancing next cursor;
  at exhaustion no item is reported. It is not a borrowed iterator and makes
  no guarantee when the caller supplies a different snapshot next time.

The independent Rust `BTreeMap` oracle in `compiler/rable-logic/tests/hash_map_model.rs`
checks 540 histories (all five initial capacities, repeated/maximal keys),
checks the logical map separately from cyclic physical placement, repeats
colliding/maximal keys, observes all initialized fields, checks old values,
checks denial and invalid requests leave stale fields intact, and compares
iteration's full key/value map. A false allocation-denial success contract
must be refuted. Tests use typed source/MIR and no generated executable.

## Fixed decoded ordinary model correspondence

The separate `compiler/rable-codegen/tests/associative_model.rs` fixture
resolves `hash_map_model`, `hash_set_model` and the actual
`library/associative_model_probe.rb` source, verifies that exact ordinary
MIR, and emits one fixed ELF for observation in the independent CPU model.
A Rust `BTreeMap`/`BTreeSet` oracle constructs 30 bounded observation cells
(63 packed bits): membership, insertion/replacement/removal outcomes,
capacity denial/growth, old values, and snapshot cursor values/positions.
MIR and the exact full-width decoded return agree, including each packed
cell. This test passes on isolated candidate `6920160686042b9353fedcbd4379a3102141bbbb`.
The image is retained non-executable for modeled observation and is never
launched as a generated host process. This demonstrates fixed ordinary
machine-code correspondence, not allocator-backed storage, arbitrary key
widths, a new ownership build profile, or physical allocation evidence.
The heap-backed milestones below therefore remain open.

## Dynamic logical owner reference (separate source candidate)

[`dynamic_map_reference`](../compiler/rable-semantics/src/dynamic_map_reference.rs)
is an independent semantic model for dynamic-capacity Copy `u64` key/value
maps, not a Rable source API. It uses the existing `ReserveResponse` and
`LoanMode` vocabulary without widening the sealed byte-owner machine
profiles. The model's backing is a mathematical `Vec<Entry>`: every slot
has an initialized Boolean occupancy tag, key and value lanes, and only
occupied entries contribute to membership. The proposed packed entry
extent of 17 bytes is checked for overflow but not a native layout promise.
The model supports different requested capacities up to a configurable
4096-slot horizon and a separate total-live-plus-temporary limit. The limit
means inconclusive/outside profile, not real OOM. Host Rust allocation only
stores the bounded simulation data; the target allocation answer is supplied
explicitly as a value.

The `Store` transition commits only a checked mathematical candidate. It
keeps separate monotonically minted owner, allocation and loan identities.
The live and retired/ended identity sets partition each minted namespace;
there is no constructor from a copied snapshot. Move preserves exact owner
and backing, and drop retires owner and its backing once. Rehash preserves
owner identity and exact old logical members, initializes the complete new
table, places occupied entries by the new cyclic hash modulo, and commits a
fresh backing while retiring the old once. Capacity overflow, no-op,
missing modeled response, model horizon and explicit allocation denial are
separate. No-op/overflow consume no response, denial consumes one and
leaves every owner, slot, peer, loan and identity frontier unchanged;
errors commit no domain state. The aggregate budget charges both the old
and proposed new table before rehash. Insertion never implicitly allocates;
a full result returns the unconsumed key/value. Removal clears only the
occupancy bit (stale initialized payload is not membership).

A direct lender is suspended during an active loan in this conservative
model. Shared holders read the exact frozen table and may coexist, exclusive
holders can mutate and resize with unchanged owner identity, and forwarding,
move/drop of a lender or holder, and shared writes reject. A shared cursor
records the opaque originating store instance, precise loan identity, owner
identity and revision; every
successful step advances to the next occupied slot and an ended/reused
holder cannot resurrect an old cursor. Equal numeric identities or even
identical copied observations from another store confer no authority. This
is a scoped whole-owner model,
not general source lifetimes, mutable/owning iteration or non-Copy drop.

The separate `dynamic_map_owner` Rust test suite compares the entire physical
slot vector and logical `BTreeMap` with an independent cyclic-offset oracle
across 32 complete allocation-choice vectors, initial capacities 0/1/3/7,
growth to 11/37/257, collision/replacement/removal and missing responses.
It checks exact denial/overflow/limit behavior, temporary peak accounting,
peer preservation, scoped alias errors, cursor re-use, transfer/retirement
and identity exhaustion. Five guarded Rust semantic tests pass, including
the independent-store
cursor rejection; the code remains a model. No generated process or target
allocator is exercised. The separate checked Lean placement-trace model
proves arbitrary predicate
counts for accepted rehashes (16 axiom-audited theorem reports); neither that
theorem nor these tests establish native
refinement or authorize a public `HashMap` build.

## Owned `HashMap<K,V>` / `HashSet<T>` milestones

1. Reuse typed owner layout and allocation semantics rather than add a
   second arbitrary allocator. Start with fixed nonzero-sized Copy key and
   value shapes. A table owner binds allocation identity, slot capacity,
   initialized occupancy/state lanes and entry layout. Only occupied slots
   can expose a key/value; check alignment, slot offset/stride and overflow
   before memory access. No user pointer or byte cast may forge identity.
2. Define static `Eq` and `Hash` laws for admitted types (equality equivalence,
   `eq(a,b) => hash(a)==hash(b)`, exact shape and deterministic evaluation).
   Use a simple admitted hash initially and test deliberately constant hashes;
   a production hash will need separate performance and adversarial-input
   review. Collision resolution must terminate and preserve exact unique
   membership. A future early-stop probe requires a proved tombstone or
   backward-shift invariant; do not silently reuse the full-scan deletion.
3. `try_insert` returns existing value on replacement; new insertion must
   preserve unique key and exact value, with typed error for capacity overflow
   or allocation denial. On non-Copy future errors return the unconsumed key
   and value, not just a Boolean. `remove` transfers exactly one occupied
   value; no absent deletion or double drop. `HashSet<T>` is the same key
   model with no logical payload; absence, replacement, cardinality and
   duplicate insertion follow from the map semantics, not duplicated tables.
4. Rehash requires an isolated allocation transaction: validate new capacity
   and byte extents before allocation; build only initialized slots in the
   new owner; retain old state through failure; on any failed intermediate
   step drop only initialized temporary entries and release the temporary
   allocation once. Commit new table only after proving an exact bijection
   of old key/value entries, then release old storage once. For non-Copy
   elements a move journal or rollback protocol must prevent simultaneous
   ownership; this is deliberately beyond the Copy model. OOM can never
   be conflated with absence or a collision; capacity overflow precedes OOM.
5. Add shared `iter` borrowing the exact live table/version; prohibit
   resize/move/drop while live. Its full cursor traversal yields each
   occupied entry exactly once with no fixed order guarantee across rehash.
   Mutable iteration returns disjoint value loans while keys remain
   immutable; prohibit duplicate mutable alias and escaping borrow. Owned
   `into_iter` consumes the owner, transfers each remaining entry at most
   once, drops all untouched entries once on early iterator drop and releases
   storage once. These require explicit MIR lifetime/loan and Drop proofs.
6. Admission requires independent typed/reference, byte-layout and decoded
   machine correspondence for empty/full/zero-capacity, equal-hash distinct
   keys, arbitrary key/value widths, modulo overflow guards, replacement,
   remove at cluster head/tail, repeated growth, denial of each allocation,
   unchanged independent peer, lifetime/alias negatives and cleanup. First
   validate closed model-only fixed programs, then exact approved native
   fixtures; public compiler routes remain separate until that evidence.

No network/host file access is needed for the model. This plan is not a claim
that generic dynamic `HashMap<K,V>`, `HashSet<T>` or owning iterators already
exist in Rable.


## Set facade and generic key admission

The independent `hash_set_model.rb` candidate delegates storage, lookup,
collision placement, deletion and modeled growth to the same four-slot
`HashMapModel`. Its representation requires every occupied value to be zero;
this neutral payload is not a sentinel and never determines membership.
`set_insert` returns 0 for an absent key inserted successfully, 1 for an
existing key (including a full set), and 2 for an absent key with no free
slot. The latter two preserve the exact previous representation. Removal
returns a Boolean, does not remove another key with the same hash, preserves
all absent-removal fields, and decrements cardinality exactly once on success.
Growth keeps both membership directions and preserves the exact old state on
invalid capacity or modeled denial. A snapshot cursor delegates to the map
and yields only keys, each once when traversing the same snapshot. The set
does not duplicate the map's probe, compaction, or rehash engine.
The independent test resolves both actual modules, compares membership with
Rust `BTreeSet`, checks every initialized slot (including stale fields),
covers 0 and maximal u64 keys, collisions, full duplicate insertion and
allocation-denial rollback, and refutes a false duplicate-insertion claim.
The combined resolved map/set source contracts and 181 set-oracle histories
pass in the isolated model candidate; the false duplicate-insertion contract
is refuted. Nothing here allocates real heap storage or admits a new native
associative-owner profile. The fixed ordinary decoded fixture above is
separate from this mathematical source/reference evidence.

A future `HashMap<K,V>`/`HashSet<K>` must not accept an unchecked
`Eq`/`Hash` declaration as a proof axiom. Begin with a closed set of
supported Copy scalar and nominal record key shapes. Generate a pure,
deterministic equality and hash for each *exact canonical type identity*.
For scalar keys equality is exact value equality. For record keys the
initial profile compares all ordered fields recursively using admitted
scalar equality, not padding bytes, pointer identity, or a potentially
colliding fingerprint. Hash is a pure total function of canonical fields;
initially a deliberately simple bounded mapping is enough. Prove these
laws for the concrete admitted shape before allowing it in associative
storage:

- Reflexivity: for every in-domain key x, eq(x,x).
- Symmetry and transitivity: eq(x,y) iff eq(y,x), and eq(x,y) and
  eq(y,z) imply eq(x,z). Nominally different shapes are never comparable.
- Hash consistency: eq(x,y) implies hash(x)=hash(y). The converse is not
  required; two distinct keys with identical hash are still distinct entries.
- Memory and evaluation: decoding a canonical initialized key reconstructs
  the precise nominal value; equality and hash are total, deterministic
  and effect-free for all admitted inputs, not merely sampled. No mutation
  of a live key while present; no external callbacks, random state,
  allocator or pointer arithmetic in the initial hash profile.

Existing static trait bounds can describe an API signature but do not yet
establish these universally quantified laws for arbitrary user methods.
If custom implementations are later admitted, bind their verified
definitions, nominal instantiation and exact law witnesses to the
associated collection graph; a missing/refuted/unknown obligation rejects
admission. Do not remove the concrete shape gate until that composition
is implemented. A model can test both a constant hash (every key collides)
and a field-based deterministic hash, without assuming hash implies
identity. A non-injective hash must not hide an equal key after deletion.

The next concrete model step is slot-based storage with separate key shape
and equal/hash witness, so lookup compares the verified equality operation
rather than the home index. Establish that each occupied slot denotes
one unique equivalence class, that put on an equal key is exact replacement
of its value (retaining the canonical stored key), and that successful
new insertion adds precisely one new class. Absent removal and full
insertion preserve every initialized field. Rehash is a bijection of
equivalence classes with exact retained values; the physical slot order
may change. Then the generic set facade above becomes the value-free
specialization of the same model without a second allocator or hashed
storage engine. Initially retain full scan to make deletion semantics
obvious; separately prove probe reachability/tombstone invariants before
introducing a faster stop-at-empty lookup.

Required acceptance cases include keys of each admitted scalar width and
signed extrema; bools; nested supported Copy record fields and nominal
shapes with equal encodings; constant-hash collision clusters and wraps;
equal-key duplicate insertion/replacement; full/zero-capacity and absent
removals; exact no-change on denied growth; stable value association after
repeated growth; invalid equality reflexivity/symmetry/transitivity and
hash-consistency contracts; unsupported effectful/key mutation rejected.
The borrowed, mutable-value and consuming iterators described earlier
remain distinct from the snapshot cursor. No arbitrary hash algorithm,
unrestricted ownership, real memory or native claim is being added by
this set facade.
