# Minimum-tier source classification and model-only public extension

The public-extension candidate uses the same heap-map build route and
`lower_source_minimum_tier(source)` / `verify_minimum_tier(source)` to select
Slots8, Slots16 or Slots64 from the exact stored literal reserve sites.
These source/proof APIs themselves cannot publish or execute a program. The existing default and explicit with-tier APIs retain
their original meaning.

## Deterministic selection

One strict raw-source structural parse uses the existing finite Slots64
shape horizon, without proving or emitting any candidate. It rejects
unsupported source/type/alias/effect/control-flow shapes or a dynamic,
non-power-of-two or overflowing literal capacity before selection. Inspect
all stored Reserve targets in that exact source graph, including operations
after a possible missing-response prefix and statically no-op requests.
No other numeric literal, comment, actual allocation outcome, heuristic
or caller-supplied target can influence selection.

| Largest stored reserve request (slots) | Exact minimum tier |
|---|---|
| None, 0, 2, 4, 8 | Slots8 |
| 16 | Slots16 |
| 32, 64 | Slots64 |

Recheck every stored reserve against that chosen tier and seal it in the
graph with the original source bytes. The exact operations do not change.
The proof of that graph uses the same independent finite replay and all
complete and shorter histories as the explicit tier proof. False or
inconclusive proof cannot cause an alternative tier or backend attempt.

Tests compare minimum classification with explicit tier graphs/proof
histories for every valid capacity and multiple-site sources in varied
order, exact no-reserve/narrow compatibility, wrong tier rejection,
capacity 1/3/17/65/257/overflow, dynamic expressions, unsupported
types/effects/branches/modules and refuted contracts. The existing
selected-tier linker tests reject test-only private wide artifacts and
wrong explicit tier proofs. New compile-only wide source cases also compare
all histories of the published original and keep legacy narrow bytes unchanged.

## Activation gate (public candidate)

Publication to main still requires exact wider independent machine acceptance,
separate controlled fixed native runs, integrated checks and CI. The candidate
uses the sealed minimum-tier proof in the existing model-only heap-map build. This is
the sole route, not a fallback. Preserve old Slots8 runtime compiler flags
and absence of a tier marker. Slots16/64 use only their exact separately
validated private runtime variant and immutable read-only marker value
(LE u64 16/64); missing/duplicate/wrong marker rejects.

Generalize the existing pure source/reference preparation to the sealed
tier, then compare the selected proof with the reference and the same
decoded tier on every full/short schedule. Bind original source bytes,
selected graph tier, runtime marker, original held image/descriptor,
allocation consumption, owner/backing identities and exact byte footprints.
Private fixed wider literal checks remain as independent evidence and
may not be replaced by the generic gate.

Only the existing model-matched publication capability can publish that
same retained original mode0500 via atomic no-clobber hard link in the
destination filesystem. No generated process during any build,
no arbitrary native host authority, no fixture-only verification reuse
for different source, and no retry on failed narrow or wide gate.
Retain existing wrong-marker, same-source wrong-tier and changed inode
negatives; add independent public custom wide sources, exact selected
tier/report, strict no-fallback/output rejection and old narrow artifact
compatibility regressions. The candidate includes the exact CLI help/report and documentation update.

This is still a bounded one-frame u64/u64 Copy associative owner,
not generic Eq/Hash admission, an unrestricted heap, a borrowed
iterator or arbitrary operating-system/allocator refinement.
