# Fixed all-width O0 native smoke (observed)

The separately ignored, private twenty-case width smoke ran once on exact
`f0ee532c` after explicit approval and an independent preflight of every
retained original image. Normal tests verify and retain data only; they do
not repeat the physical observation. The existing Cranelift baseline was
compared as decoded data and never executed in this gate.

The fixtures are the fixed subset of the independently checked closed-width
sources: minimum signed values of all four widths, maximum unsigned values
of all four widths, both bool values, signed and finite-width shifts, wide
shift, signed division/remainder, unsigned division, narrowing/widening
casts and checked negation. The preflight compares original source
interpretation, actual owned x86 model, old backend model, and the complete
canonical result word. Before and after each approved child, the same
retained original inode, complete bytes, mode and private directory are
checked; the child uses a fixed bounded execution with no caller-supplied
source, path, executable or arguments. No retry or fallback is admitted.

The observed normal Linux low exit bytes, in fixture order, were:

```
128 0 0 0 255 255 255 255 1 0 252 0 255 254 255 85 255 128 255 127
```

The complete signed/unsigned values, exact guards and canonical full-word
transport remain independently decoded model evidence, not physical
observations. The smoke covers fixed closed, acyclic, parameterless scalar
programs only. It does not admit general width-aware function calls, ranked
loops, aggregates, effects, arbitrary paths or a public/default own backend.
The wider ordinary/object/effect parity gates and removal of Cranelift
remain separate and open.
