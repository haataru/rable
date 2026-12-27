# Explicit bounded resource build profile

This is the closed byte-owner build candidate. Standalone source proof and
native publication are separate gates; a release must record the complete
acceptance and package smoke results for its own immutable candidate SHA.
The ordinary default `build`, `run`, and `validate` routes do not select
this profile automatically.

```sh
rable verify-resource examples/closed-resource/fresh-reader.rb --json
rable build examples/closed-resource/fresh-reader.rb --profile resource -o /tmp/fresh-reader
rable build examples/closed-resource/moved-owners.rb --profile resource -o /tmp/moved-owners
```

Use a fresh destination on Linux x86-64, with the compiler's existing host
toolchain and fixed native support runtime available. The explicit `build`
returns success only after publication. The compiled program's `u8` return
is its Linux process exit, including legitimate value 255. The examples
have independent modeled exit sets `[17, 173]` and `[21, 22, 255]`;
their ordinary expected process observations are 173 and 255 respectively.
`verify-resource` remains proof-only: `admitted: false` is not a native build
result, and an unknown obligation does not count as a proof.

## Exact admitted scope

- Standalone source without imports, modules, or public visibility markers;
  verified non-generic functions with exactly `effects [Alloc]`.
- A closed parameterless `main() -> u8` with no caller assumption; bounded
  acyclic resource call/control graph. The supported scalar roles are
  `u8`, `u64`, and `bool`.
- Ordinary compositional `Vec<u8>` owners, explicit transfer and cleanup,
  checked shared/exclusive loans and owner-valued function returns; at most
  four live owners and capacity at most 64 bytes per owner.
- At most 64 reachable function frames, 2 parameters per frame, 256 role
  slots, and call depth 8, additionally subject to existing proof and
  compiled-frame limits. At most 3 possible positive reserve sites per
  complete expanded path (including repeated calls), and 4096 modeled
  trace events. Dynamic branch-specific execution still has to verify.
- Fixed compiler-owned storage primitives. No general heap-backed typed
  `Vec<T>`, arbitrary lifetimes, general `Drop`, File, stdin/stdout, network,
  foreign pointers or environment input are admitted by this profile.

Compilation binds the exact verified graph and original linked image. It
exhausts all `2^K` bounded allocation response schedules for the sealed
upper bound `K`, compares complete source/role traces against actual decoded
machine observations, and rejects incomplete or unknown checks. The private image stays
read-only and non-executable until model admission; its held descriptor,
identity and bytes must agree before and after the permission transition.
The reported all-available exit is modeled. Compilation does not launch a
generated program. Separate fixed-source Linux regression and packaged
example executions check ordinary exits, unchanged unused input and empty
output, not physical allocation paths or a physical heap trace.
It is finite translation validation of the supported profile, not a universal
machine-code equivalence proof, general lifetime guarantee, hostile-process
sandbox, or security audit.

The original validated ELF is atomically installed without replacing an
existing file or symlink. Invalid proof, unsupported graph, model mismatch
or publication failure produces no new artifact;
no different backend is tried automatically.

## Candidate release smoke

The optional `--resource-profile` switch to
`tests/integration/research-release-smoke.py` adds thirteen checks for the two
fixed examples outside the source checkout. It checks proof-only results,
complete modeled reports, ordinary process status of the published unchanged
ELFs with unused input and empty output, and no-clobber behavior, plus a false
contract and a four-growth-site graph which is provable but outside executable
admission. Together with the existing three optional I/O profiles it gives 51
checks; without this switch the previous 38-check suite is unchanged. Record
actual results only after running the packaged binaries for the candidate.
