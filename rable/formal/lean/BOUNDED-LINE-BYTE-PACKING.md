# Independent bounded line transport proof

`BoundedLineBytePacking.lean` checks the mathematical transport of a bounded
raw input record: two little-endian base-256 words, an active prefix of at
most 16 bytes, zero inactive padding, and the overlong sentinel 17. This
complements `BoundedLineAccumulator.lean`, which proves frame boundaries
rather than the packed representation. It models the arithmetic intended
by `rable/library/temperature_line_transport.rb` and the existing
`rable/examples/temperature-line-app/host.c`: it is not an extraction from,
or an end-to-end refinement proof of, either implementation.

The model uses a list of natural digits with the exact octet assumption
`Octets xs := ∀ b ∈ xs, b < 256`. All byte-domain and arbitrary-list
statements are proved algebraically/inductively rather than enumerating
finite input buffers.

* `pack_bound`, `unpack_pack`, `pack_unpack`, `unpack_pad` establish
  the base-256 representation bound, both inverse directions, and exact
  high-digit zero padding.
* `line_word_bounds`, `decode_line_exact`, `line_active_prefix`,
  `line_inactive_padding` and `reencode_words` show that splitting with
  `take 8` and `drop 8` retains precisely the first sixteen octets, that
  each word fits below 2^64, that decoding restores the prefix and
  inactive zeros, and that decoding arbitrary admissible words and
  re-encoding all sixteen bytes preserves both words.
* `append_line_exact`, `append_preserves_word_bounds` and
  `fold_append_exact` show that appending into the next unused position
  uses the exact arithmetic weight 256^position, in the correct half,
  with the other half unchanged and no overflow in a 64-bit word for
  well-formed octets. When already full, appending sets the sentinel
  but never changes the packed words; `stored_used_exact` and
  `overflow_sentinel_exact` distinguish physical prefix length (0..16)
  from the helper's sentinel (17).
* `next_full_boundary`, `seventeenth_non_lf`,
  `read_terminal_keeps_prefix`, `read_non_lf_exact` and
  `nonterminal_advances` distinguish LF, empty/partial EOF, read error
  and a seventeenth non-LF byte. LF at the full prefix is a valid line;
  EOF there is a partial final line. A non-LF seventeenth byte is
  overlong, retains the sixteen-byte prefix and passes sentinel 17.
  Host read-error, EOF and LF do not append a byte. A completed
  nonterminal response must advance the stored count by one.
  `continuing_attempts_bound` and `seventeen_cannot_continue` prove
  that an empty-prefix invocation can consume at most sixteen
  nonterminal responses and must stop after at most seventeen
  completed responses. Stop means the caller does not continue reading
  after the first terminal response.

Codegen still needs its own proof/translation checks to establish that
machine shifts, ABI values and concrete read statuses refine these
mathematical definitions. In particular, this proof does not imply
actual read liveness, source/parser correctness, machine-code
refinement, or correctness on concurrent/unmodeled host events. The
read-error event here is a completed model response with the prefix
unchanged. No external axioms about Rable are assumed.

Run with Lean 4.19.0:

```sh
bash rable/formal/lean/check-bounded-line-byte-packing.sh
```

The checker promotes warnings to errors and checks all 30 theorem axiom
reports against the existing project allowlist (`propext`, `Classical.choice`,
`Quot.sound`); `sorryAx` and a missing report are rejected. Only the
natural-number arithmetic/finite list model is checked by Lean.
