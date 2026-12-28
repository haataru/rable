# Fixed dynamic Copy and wide-direct O0 native smoke (observed)

Each separately ignored smoke ran once on its exact source tip after
explicit approval and complete independent preflight of every retained
original image. Normal tests verify and retain data only; they do not
repeat any physical observation. The existing Cranelift baseline is
compared as decoded data and never executed in either gate.

## Dynamic Copy (`d770efd4`)

The five fixed original cases are an indexed array replacement/read, an
indexed nominal record array replacement/read, an equal-payload selector
case with constant result, a signed minimum read, and a record containing
an empty projected array. Their normal Linux low exit bytes, in fixture
order, were:

```
42 42 42 0 0
```

The independent original source/decoded model comparison checks each
selected finite nominal arm, full index and bounds, exact stage/commit lane
trace, and complete canonical return word. Equal payloads or exit statuses
cannot hide an incorrect selected arm from that model. The actual Linux
observations above are low status bytes only; neither full values nor
physical selected-lane events were observed.

## Wide-direct scalar calls (`cd4eb379`)

The six fixed originals exercise mixed signed/unsigned/Bool transport,
nested calls with signed shifts, six distinct argument roles including
signed minimum, signed division, repeated calls returning full-width u16,
and distinct same-result callees. Their normal Linux low exit bytes, in
fixture order, were:

```
255 252 0 254 255 42
```

The independent source/actual decoded ABI trace checks original function
and call identity, all full typed argument words and immediate destination
commits, the complete canonical return and exact per-function guards. The
observed Linux low status bytes do not themselves establish full return
words, guard decisions or argument/return chronology.

For both gates, original files kept exact inode, complete bytes, mode and
private directory before and after each bounded approved child. No
caller-supplied source, path, executable, arguments, retries or fallback
were admitted. These are fixed closed local Copy projections and bounded
acyclic scalar-only direct call graphs, not arbitrary dynamic pointer
access, aggregate ABI, recursion, heap/loan effects or a public/default own
backend. Full compiler replacement remains open.
