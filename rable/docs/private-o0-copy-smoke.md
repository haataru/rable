# Fixed Copy aggregate O0 native smoke (observed)

The private, separately ignored seven-case Copy smoke ran once on exact
`64ba88a3`, after explicit approval and independent preflight of every
retained original image. Normal tests verify and retain data only; they do
not repeat the physical observation. The existing Cranelift baseline is
compared as decoded data and never executed in this gate.

The seven original fixtures are nested record copying and field replacement,
fixed array copying and indexing, array self-assignment, scalar field
arithmetic, empty array copying/length, record array element replacement,
and a nominal-record branch returning the signed minimum. The preflight
compares the original source evaluation, full typed source stage/commit lane
trace with the independently decoded actual machine trace, canonical full
return word, and separately decoded old backend data. It rejects a same-result
incorrect lane, nominal projection or missing stage. Every original file
retains exact inode, complete bytes, mode and private directory before and
after each approved child. No caller-supplied source, path, executable,
arguments, retry or fallback is admitted.

Observed normal Linux low exit bytes, in fixture order:

```
42 42 42 42 0 42 128
```

The full signed return word and complete stage/commit lane observations are
independent model evidence, not physical observations. Equal process statuses
cannot establish equal aggregate behavior. These are fixed closed local Copy
programs, not arbitrary aggregate call/return ABI, dynamic projections,
heap/loan effects, public/default own backend selection or full compiler
replacement. Those parity gates remain separate and open.
