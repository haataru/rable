# Fixed ranked-loop O0 native smoke (observed)

The private, separately ignored six-case smoke ran once on exact
`da70f267`, after explicit approval and independent preflight of every
retained original image. Normal tests verify and retain data only; they do
not repeat the physical observation. The existing Cranelift baseline is
compared as decoded data and never executed in this gate.

The six fixed fixtures are a ranked while loop returning its counter, a
signed for loop with continue and break, a reversed range, a zero-iteration
while loop, a ranked loop whose constant result would hide skipped work, and
nested ranked loops. The preflight compares original source interpretation,
exact independent source/decoded edge chronology, actual full canonical
return, and separately decoded old backend data. It rejects a same-result
skipped loop or a redirected backedge. All original files retain exact
identity, full bytes, mode and private directory before and after the
approved child; no caller-supplied source, path, executable, arguments,
retry or fallback is admitted.

Observed normal Linux low exit bytes, in fixture order:

```
3 42 42 42 42 42
```

The full return words and dynamic iteration/branch chronology are independent
model evidence, not physical observations. Five equal statuses do not prove
that their loops executed identically. These tests cover fixed closed,
parameterless ranked scalar loops, not arbitrary source, calls, aggregate
or effect loops, or public/default own backend selection. Full compiler
replacement and the remaining ordinary/object/effect parity gates are open.
