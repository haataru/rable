# Private verified backend interface (migration seam)

This test-only seam moves the seven independently checked executable scopes
behind a common consumption boundary without expanding their accepted source
subsets. It is not a public `build` switch or automatic profile selector.
An explicit closed scalar, closed width, closed scalar direct-call, or
ranked scalar loop, fixed Copy aggregate, dynamic Copy projection, or wide
scalar direct-call request carries only the original sealed `VerifiedProgram`.
The selected route either produces and independently checks one immutable
candidate or rejects. There is no retry against another private route and
no fallback to Cranelift. Existing public codegen paths are unchanged.

## Retained data, not a capability

The returned modelled executable retains its original route-specific
artifact and observation, rather than reducing a verified result to an
unchecked byte buffer. The full machine return word remains distinct from
the projected status byte. Direct-call observations retain the complete
independent ABI trace. The source binding that each existing artifact
supports is repeatable against the original proof and route; unsupported
scope or changed proof must fail closed. No method installs, writes, or
launches the artifact. Successful model comparison is finite evidence for
that deterministic closed state, not a universal proof or permission to
run. Physical fixed tests remain distinct and explicitly controlled.

## Next integration boundaries

- Extend the private request only after each new producer has an independent
  verifier/model acceptance. In particular, width-aware direct calls, fixed
  Copy aggregates, aggregate ABI, dynamic projections, effects/ownership and
  runtime/link companions retain distinct pending gates. A preliminary
  assembler or source plan cannot issue a modelled executable.
- The private separate typed object request now covers selected noncalling,
  selected closed direct-call, and checked all-width scalar ET_REL scopes.
  It retains the selected original source root,
  exact signature, object export/section/reloc identities and appropriate
  model observations. Checked scalar entry witnesses retain the exact raw
  modeled input and full status/value, distinct from an ELF process status.
  One finite observation does not certify the general external ABI. No
  synthetic source `main` or unresolved callable identity is admitted.
- Map every existing public command/API and explicit/implicit native profile
  onto a proof-owned producer once independently parity-tested. The final
  dispatcher must choose a single producer from the existing admission
  result and target, not probe alternatives until one accepts. Preserve
  existing source, effect, ownership, proof and resource boundaries. No new
  generic source admission follows from adding another producer.
- Only after the complete ordinary/object/effect corpus, independent
  decoder/semantic/model checks, reproducible release, and dependency audit
  pass may the public route switch to the owned backend and Cranelift be
  removed. Bootstrap and optimization levels remain later separate goals.
