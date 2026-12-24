# Workspace admission command

One standalone program exercises ordinary source-level standard I/O and an
owned dynamically reserved buffer without host application glue. It is a
small resource-admission probe, not a general command interpreter.

| Input | Output | Exit |
| --- | --- | --- |
| P | P | 0 (ping, no positive allocation) |
| W | Y | 0 (1 MiB reservation and initialized acknowledgment) |
| W when reservation denied | N | 5 |
| Any other byte | ? | 4 |
| EOF | none | 1 |
| Read error | none | 2 |
| Write error | none acknowledged | 3 |

The one-mebibyte reservation is deliberate: this command probes availability
of the full bounded-workspace profile, not whether two bytes alone fit.
It confirms reservation and use of the initialized prefix during this process;
it does not promise future physical memory availability (for example Linux
overcommit) and does not retain the reservation after responding.

The W command stores a tag and acknowledgment byte in the owned buffer,
reads back both initialized bytes, and releases the owner before writing.
Exit 6 is an excluded internal record-mismatch sentinel. Admission explores
all modeled ordinary I/O and allocation responses, checks bounds and drop,
and excludes that sentinel from normal returns. It proves the declared
return-set contract, not an arbitrary external stdout relation. The native
test oracle separately checks exact response bytes and status for each input.

From the repository root, using the pinned compiler and host toolchain:

```sh
bash rable/tests/integration/check-workspace-command.sh /absolute/path/to/rable
```

The acceptance script tests all 256 byte commands both ordinarily and under a
512 KiB Linux address-space limit (util-linux prlimit, applied immediately
before exec) that forces actual reservation denial. It
also tests EOF, reading and writing with closed descriptors, and extra input.
Two near-miss programs are generated in scratch storage: one excludes the
allocation-denial return value, and the other corrupts the stored
acknowledgment byte. Both must be refuted before a native artifact is emitted.
The ELF includes both required private runtimes and no dynamic interpreter.

Current limitations: a closed main, one read and one write site, one owned byte
buffer, and explicit effects. There are no general heap-borrowing helpers,
arbitrary file calls, or streams of commands. The
[owned text roadmap](../../docs/byte-buffer-text-roadmap.md) records the next
concrete steps toward source String support.
