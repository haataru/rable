# Security

Rable is a research compiler, not a sandbox or a production safety certification. Use trusted source files, proof terms, proof artifacts, binaries and development tools. In particular, `rable run` and ordinary executable `rable validate` can execute a freshly generated binary on the host. Some effect-profile validation routes observe only modeled responses. The dedicated `build-byte-stdio`, `build-line-report` and `build-stream-report` commands, and the explicit `build --profile resource`, `build --profile typed-sequence` and `build --profile file-prefix` routes, also execute their checked candidate on controlled local fixtures before publishing an output. The two closed ownership builds first compare complete bounded modeled histories, then check one ordinary process on the exact retained image. That physical check observes the expected exit and controlled descriptors, not the physical allocator or ownership trace. The file-prefix build compares representative abstract transport histories and uses only controlled scratch input.txt files, never a caller-supplied runtime input. A published file-prefix ELF uses a fixed relative read-only input.txt in the chosen trusted working directory; this does not establish a filesystem confinement guarantee. The explicit `build --profile text` route instead validates all bounded allocation histories with independent source, byte and decoded-machine models of the exact retained image; no generated artifact is executed during compilation. Separately, fixed trusted Text regression programs have been exercised in Linux, not arbitrary Text programs or physical allocator traces. Those finite validation cases are not a sandbox for hostile source code, concurrent hostile filesystem changes or arbitrary host behavior. A step budget in the interpreter is not process isolation.

## Audit status

No comprehensive security audit or production safety certification has been completed. The project includes focused internal reviews and regression tests of selected components, including the [dependent proof kernel](rable/docs/kernel-audit.md) and [named proof modules](rable/docs/named-module-audit.md). These are not a project-wide independent security audit.

## What verification covers

Contracts are interpreted over the supported MIR semantics. A wrong specification can be proved, and errors in the frontend, verification-condition generator, solver, proof checker, backend or host tools may invalidate conclusions. The x86 model is partial; an unimplemented instruction or exhausted execution budget is inconclusive, not success. A comparison on a single input is not a theorem about all executions. Tessera checks explicit terms separately and is not the trust anchor for MIR admission.

## Reporting a concern

For a non-sensitive correctness bug, include the revision, a minimal input, the command, and the observed and expected outcomes in a GitHub issue. Remove credentials, private paths and unrelated data.

If a report concerns a possible security issue, do not post sensitive details publicly. Use a private reporting option on the repository's Security tab if one is offered. If no private option is displayed, open an issue asking the maintainer for a private channel without including the details. This project makes no guaranteed response-time or supported-release commitment.
