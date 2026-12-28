# Own O0 effect caller source plans

These private plans retain existing exact proof tokens, not executable
admission. They do not alter public/default builds or effect semantics.

## Byte stdio

The original VerifiedPureByteIo binds an exact source-local CFG and
original ordinary VerifiedProgram with its resolved helper index. The
plan retains that immutable identity, selected acyclic scalar call
closure and full check proofs. It checks every source block and
independently replays all 514 original normal observations. The data
paths use the actual ordinary interpreter on the read byte, not a
table inferred from expected outputs. No table is passed to the future
emitter as a replacement for the real helper.

The unchanged trusted runtime exports rable_io_read_byte and
rable_io_write_byte. Full RAX read words 0..255 are bytes, 256 EOF,
257 host error; non-data initializes byte to zero. Call the exact
checked scalar wrapper via u8 argument full word only on success;
RAX status must equal zero and RDX be in 0..255. Write the actual
returned byte only; RAX 0 or -1 means success/failure, other values
trap. Source exit codes 0/3 for write success/error, 1/2 for EOF/read
error. No allocation, arbitrary descriptors or added syscalls.

The future own callback object can use the existing selected ordinary
scalar O0 lowering on the retained proof and index. It must not
synthesize a CanonicalProgram or select a same-spelled helper. Own
call-site and link/decoder validation remain separate. The original
effect runtime/startup remains a compiler-owned linked component.

## Fixed file prefix

The second source plan retains the original VerifiedFilePrefixComposite,
symbolic acquisition proof, exact graph/typed roles (three logical
owners and independently typed read-only File), fixed input.txt path,
0..16 initialized prefix bound and positive read-request bound N+1.
Original CFG and cutpoint/remaining-extent ranking are retained.
The plan checks original concrete role IDs at all reserve, open, main
read, distinct probe, EOF snapshot, consuming close and cleanup sites.
It rebinds all 10/16 original symbolic terminal families, including
close-error precedence, to the existing independent lifecycle rule.

Runtime remains the existing verified-profile buffer/file support object.
Physical zero is the absent storage token, including logical live empty
zero-capacity buffers. Positive allocation uses the existing New reply
or exact -7 denial. File open uses the high-bit nonzero-serial opaque
File token or existing ordinary 1/3 failures. Positive read count must
be no greater than the positive exact request; 0 EOF, -10 host error,
other replies trap. The main and probe capacities/initialized extent
are checked before/after; a probe is never acknowledged main data.
Close consumes the File on 0/-10 alike; failure overrides acquisition.
Drop only releases a nonzero storage token and requires zero reply.

Only proof-owned Snapshot copies active bytes little-endian into two
independent zero-initialized words and used. Only Ready, after all
owners/file and primary are zero, complete/closed/ready are true, and
used matches total and lies within N, invokes the actual private
three-word conditional wrapper. RAX status must be zero; RDX value
must be 0..127. Failed exits guard the full transport code 2..7 and
return code+128 with no callback. No raw pointer reads, arbitrary path,
unconditional callback, duplicate close or implicit cleanup.

The private conditional prefix ABI intentionally exposes only exact
ordinary MIR and scoped proof queries (check_proved, block_unreachable),
not VerifiedProgram. Future own O0 callback emission must use that
sealed view and the original used<=N domain, preserving the existing
ordinary unconditional selected-entry gate, rather than inventing a
proof or weakening it. Actual machine/reference gate and linked image
binding are still required. Line/stream report and wider file fold
remain separate future profiles, not implied by these two plans.
