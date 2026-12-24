# Portable proof envelope, version 1 (structural format)

This envelope is an untrusted evidence container, not a proof admission
token. The independent replay command freshly lowers the actual source,
compares exact canonical MIR, regenerates the original obligation sequence,
and independently checks every item of evidence. A successful binary
decode alone demonstrates only framing and canonical ordering.

## Binary layout

All integer fields below are fixed-width little-endian. Lengths, counts,
query IDs and row IDs are u64. Multipliers are signed i128 words and must
be positive. Strings are length-prefixed UTF-8 bytes preserved exactly;
there is no whitespace, name or query normalization.

```text
8 bytes  "RABLEPRF"
u16      version = 1
blob     exact canonical MIR program bytes
u64      query count
repeat queries:
  u64    consecutive 0-based query ID
  text   function name
  text   obligation label
  text   exact base SMT-LIB query (no model-retrieval suffix)
  u8     evidence tag
  if tag=0 (UNSAT):
    u64  branch count
    repeat branches:
      u64 multiplier count
      repeat multipliers:
        u64  canonical branch row index
        i128 strictly positive multiplier
  if tag=1 (SAT):
    u64  witness binding count
    repeat bindings:
      text declared variable name
      text canonical decimal i128 or exact "true"/"false"
```

A blob/text starts with its u64 byte length followed by precisely those
bytes. Nonempty program, function, obligation, query and binding strings
are required. Query records are ordered by consecutive IDs. Each nonempty
UNSAT branch contains 1–1024 positive multipliers with strictly increasing
row indices below 1024. A zero-branch UNSAT certificate is structurally
permitted because some normalized contradictions have no branches; replay
must still check the actual query. SAT variable names must be strictly
increasing and unique; the value text is a canonical signed decimal i128
or Boolean literal (no plus sign, leading zeros or negative zero). An empty
SAT binding list is structurally allowed for a query with no variables;
the replay checker decides whether the assignment is complete and valid.

Unknown header/version/tag, invalid UTF-8, invalid integers/ordering,
truncation, oversized collection length, incomplete payload and trailing
bytes reject decoding with an artifact byte offset. The encoder rejects
noncanonical ordering rather than sorting it or rewriting evidence. No
external references or claimed solver status are interpreted as proof.

## Independent resource limits

- Whole envelope: 64 MiB, including all framing; program bytes: 16 MiB.
- Queries: at most 8192; each query string at most 2 MiB.
- Function/obligation/witness names: at most 64 KiB each.
- SAT: at most 512 bindings per query, at most 1,000,000 across the envelope;
  value text at most 128 bytes.
- UNSAT: at most 256 branches per query, at most 1024 multipliers per
  branch; at most 1,000,000 multipliers across the envelope.

Both encoder and decoder enforce these limits. Decoder validates bounds
and a conservative minimum encoded length before allocating a collection.
The local file reader checks regular-file metadata and independently bounds
its actual read. Publication writes a fully encoded temporary file in the
destination directory and never overwrites an existing destination; it is
not a crash-durability guarantee.

This format's pure tests check canonical roundtrip, exact byte changes,
all truncations, malformed tags/UTF-8/order/value/row evidence, aggregate
budgets and bounded/no-clobber publication. They do not prove any supplied
SMT formula. The codec is deliberately distinct from the logic replay API.

## CLI generation, independent replay and build

```sh
rable generate-portable examples/linear/affine.rb -o out/affine.rprf
rable check-portable examples/linear/affine.rb out/affine.rprf --json
rable build-portable examples/linear/affine.rb out/affine.rprf -o out/affine
```

Generation may ask Z3 for candidate evidence. Before publication the driver
independently replays the generated evidence; failed or unsupported requests
cannot emit a proof artifact. Imported check and build paths do **not** call
the ordinary solver verifier: they load the bounded envelope, freshly lower
source, invoke the independent replay API and use only its returned private
admission witness. A build additionally checks the ordinary native entry
boundary and never overwrites an existing output.

The actual replay checks exact source-derived canonical MIR bytes and
regenerates the full query sequence. SAT assignments must be complete and
satisfy the actual query; UNSAT certificates independently contradict every
normalized branch. Changed labels, query text, witness/row data, missing or
extra evidence and stale source are rejected. There is no ordinary solver
fallback or direct executable build from decoded proof bytes. The logic
crate has a dedicated regression test that forbids any solver call during
replay; the CLI calls only that replay API for `check-portable` and
`build-portable`.

The check JSON schema (version 1) contains `source`, `artifact`,
`solver_used:false`, `status:verified|error`, `admitted`, total `queries`,
`sat_witnesses`, `unsat_certificates` and `stage`/`message`. The latter
are null on success; counts are null on failure. The success status applies
only after independent traversal and evidence checking, unlike identity-only
`check-mir`. Exit code 0 means independently replayed proof, 1 means
rejected/inconclusive proof or I/O error, and 2 means invalid invocation.

The replay profile is the supported independent linear fragment, not general
SMT, bitvectors, unrestricted Rable or full AnTT. Native lowering and target
machine correctness remain separate trusted components. The artifact is not a
cryptographic signature, and deterministic envelope encoding does not imply
a solver must choose the same satisfying assignment on separate generation
runs.
