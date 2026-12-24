# Independent UTF-8 owner model

[Utf8OwnerModel.lean](Utf8OwnerModel.lean) specifies a strict finite UTF-8
language independently of the Rust scanner and source verifier. Bytes are
mathematical natural numbers; the inductive grammar's productions enforce the
actual 8-bit domain. Empty strings, ASCII NUL, BOM and Unicode noncharacters
are valid. Surrogates, overlong encodings, isolated or missing continuation
bytes, and scalar values above U+10FFFF are invalid.

The productions are:

| Width | Leading octet | Restrictions |
| --- | --- | --- |
| 1 | 00..7F | No subsequent octet |
| 2 | C2..DF | One 80..BF continuation |
| 3 | E0..EF | Two continuations; E0 requires A0..BF second, ED requires 80..9F second |
| 4 | F0..F4 | Three continuations; F0 requires 90..BF second, F4 requires 80..8F second |

The restrictions express canonical minimal-width scalar encodings: disjoint
lead ranges fix width, E0/F0 rule out overlong sequences, ED excludes D800..DFFF,
and F4 excludes values above 10FFFF. The independent Boolean scanner consumes
exactly one valid production at a time and terminates by input length. Lean
checks both directions of `scanner_iff_grammar`, valid concatenation and
byte-domain membership. The boundary corpus also covers both valid scalar
extrema and malformed examples.

## Typestate transition model

An owner carries an abstract allocation identity, logical capacity, complete
initialized byte sequence and a Bytes/Text phase. Storage validity requires
initialized length within the logical capacity and bytes in range. The
abstract consuming conversion checks both storage and the complete grammar.
A successful conversion changes only the phase; a refusal returns the
identical mathematical owner. The inverse transfer preserves all storage
and returns the original owner. Text reads observe the exact initialized
byte, without modifying the owner. Raw overwrite and append reject Text.
Raw append on a Bytes owner requires spare capacity and appends exactly one
octet, never changing identity or capacity. A store update affects only the
selected finite owner index.

The checked model's refusal case is a mathematical transition used to state
failure preservation. The source `string_from_verified_utf8` API instead
requires proof of validity, and malformed conversion source is refused by
admission; it does not promise a public fallible result containing the old
owner. A valid source transfer invalidates the old lexical binding. This
model uses values, so it does not prove that the frontend prevents
duplication or use of that binding.

The 33 theorem reports include two exact source byte observations:

- [owned-utf8](../../examples/owned-utf8/main.rb): valid ASCII and lower/upper
  encoded scalar boundaries on one byte owner, surrogate bytes on a peer.
- [owned-string](../../examples/owned-string/main.rb): the concrete ten
  ASCII/cent/Euro/smiling-face bytes, retag to Text and back, retained identity,
  capacity and prefix, then appended 255 rejected by the UTF-8 predicate.
  The abstract identity is illustrative and the logical capacity is 1 MiB,
  not a particular native address. The native source also checks empty
  conversion and allocation denial.

These theorems establish mathematical specification and transition properties,
not Rust implementation correctness, LLVM/Cranelift code generation,
native allocator behavior, source proof admission completeness, or a full
refinement theorem. The source and native suites check separate concrete
executions and refusal cases. Embedded text indexing remains byte-based and
does not imply grapheme semantics or normalization. No other verifying
compiler source is used.

## Reproduce

From the repository's `rable/` directory on x86-64 Linux:

```sh
cargo build --locked -p rable-cli
bash formal/lean/check-utf8-ownership.sh --lean-only
bash formal/lean/check-utf8-ownership.sh
```

The second command checks the official Lean 4.19.0 theorem reports and excludes
unfinished proofs and custom axioms. The last additionally invokes the two
existing source/native suites (including malformed conversions and old-owner
use), and validates the owned-string fixture against decoded ELF success and
allocation-denial policies and the ordinary native exit observation. Set `LEAN` and `RABLE` for alternate installed paths.
