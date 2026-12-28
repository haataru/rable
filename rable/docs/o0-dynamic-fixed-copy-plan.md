# Private dynamic fixed-array Copy plan

The separate `copy_lower::dynamic::plan_dynamic_copy(&VerifiedProgram)`
requires a single closed verified total `main` and an acyclic live CFG. It
requires at least one original live dynamic index. The earlier fixed planner
still refuses dynamic indices. No public backend, machine admission, or
host execution is provided by this plan.

Each original dynamic projection must use an exact materialized local of
`i64`/`u64`, independently initialized and with an immediately adjacent proved
original Bounds statement. The original source predicate is retained and
compared structurally with precisely `index >= 0 && index < length`, using
its declared MIR type, root array's nominal shape and exact index expression.
No alternate proved assertion, unrelated index, check ID, silent repair or
clamping may authorize a selection. Dynamic operations in dead blocks are
conservatively unsupported; other retained proof-dead blocks become traps.

The array is a fixed rooted nominal Copy region of 1–32 elements. Its exact
stride is the flattened canonical word count of one element, and the total
word extent must agree with the original MIR layout. The planner precomputes
one complete exact typed `Region` per valid index and checks rebinding to the
original root/path, stride and selected nominal shape. Static field suffixes
are limited to that selected element. This deliberately does not require raw
pointer arithmetic; a later emitter can perform full-width checks and
bounded exact dispatch to constant frame regions. No missing/out-of-range
arm executes, and selection may never wrap or use only a low byte.

Dynamic reads copy exactly the selected shape into the disjoint RHS stage,
then commit to the original static destination. Dynamic writes first finish
all RHS stage fills and only then select and commit the exact destination
arm. In particular, `a[i] = a[j]` reads a materialized value before mutating
its original owner, not an overlapping memory copy. Source roots and index
locals must be definitely initialized along every live predecessor; partial
writes do not create an initialized root. The scalar evaluation scratch is
still distinct from the whole-value stage and source locals.

Independent future validation should retain source/guard/arm identity and
check every actual selected source/destination arm and canonical observation,
not solely integer return status. First scope remains fixed copyable arrays,
nominal record arrays, and field paths; dynamic heap/Vectors, slices,
references, arbitrary addresses, nested unmaterialized index expressions,
aggregate calls and cyclic control flow are outside this route.
