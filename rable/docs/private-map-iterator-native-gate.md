# Private borrowed Map iterator native gate

The fixed private one-frame typed Map cursor profile starts from the sealed
`VerifiedMapIterator` graph and its independent finite proof/reference
histories. It is not a public `build --profile heap-map` dialect or a general
borrow checker. Its exact Copy scalar witness uses bool/u8/i16/u64 and the
Slots8 capacity catalog (0/2/4/8), at most 64 operations, two live maps, three
positive reserve sites, two cursor activations and ten Next calls per cursor.
One active cursor freezes its lender; peer operations remain separately checked.
Explicit End restores the lender before any direct access or cleanup. No
borrow escapes, mixed Set/Map authority or arbitrary address is admitted.

The runtime has its own immutable `rable_map_iter_mode = 1`, checked sidecar
and isolated helper catalog. Begin returns the cursor token; Next returns
presence and initializes exactly two adjacent reserved eight-byte caller
cells for canonical key and value; End retires the cursor. The independent
decoder checks the actual output pointer, caller frame/marker/call offsets,
identity, frozen owner, sidecar writes, ordered physical-slot reads, stale
holes, neutral EOF output, stable repeated EOF and cleanup. The same retained
non-executable original is rechecked across all complete and shorter allocation
histories; no model comparison executes a generated process.

Two exact fixed fixtures are accepted separately:

| Fixed fixture | Histories (complete, shorter missing) | Ordinary Linux exit |
| --- | --- | --- |
| `collision_reborrow.rb` | 3 (2, 1) | 73 |
| `peer_reserve.rb` | 15 (8, 7) | 1 |

The first observes collision wrap, a stale vacancy, physical-slot order,
repeated EOF, lender access after End and a fresh borrowed cursor. The second
checks a typed signed value and peer reserve while a cursor is active, including
missing responses at sites 2, 5 and 7 (zero-based). Both fixed Linux tests
recheck the complete model gate on their exact held file, launch once in a
private bounded environment and compare ordinary status and descriptors. The
actual Linux observations are separate from mathematical proof and decoded
allocation-failure histories; they do not prove physical allocator behavior.
CI requires only these two exact ignored fixed tests after model-only checks.
No public/user-selected generated executable is launched by this profile.
