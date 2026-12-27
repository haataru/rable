# Fixed journal guest observation

This optional test is distinct from the hosted Linux freestanding tests. It
links the same verified journal_main.rb exercise scalar export with a minimal
boot harness, not a guest operating system. Multiboot v1 address fields
describe the flat physical bytes derived from the static x86-64 ELF; the
32-bit entry establishes a private stack and low-memory page tables and enters
long mode before calling the ordinary two-word SysV scalar ABI.

From the Rable repository, use the existing bounded build lane and an approved
locally built compiler. The default script only builds and checks the
relocatable object and exact static/flat image:

    bash rable/tests/integration/check-freestanding-journal-guest.sh <absolute-rable-driver>

The optional explicit second argument --boot, followed by the three SHA-256
values (object, ELF, flat) from a reviewed prepare-only invocation, starts
the fixed QEMU TCG fixture only if all three bytestrings reproduce exactly. Tool preflight requires GNU as/ld/objcopy/nm/readelf, grub-file and
Python, and for boot QEMU, timeout and prlimit. No GRUB ISO or xorriso is used.
The raw Multiboot loader compatibility was observed in the exact isolated
boot described in the [guest evidence](../../../docs/freestanding-guest-observation.md).
Static header acceptance alone does not establish it for other artifacts.

Only the two known oracle inputs from journal_hosted.c are passed: the valid
(4660, 5) and invalid scalar word (65536, 0). The guest prints both actual
64-bit ABI return words to a private debug port and signals completion through
a dedicated QEMU device. Expected trace includes (0, 1192965) and (1, 0).
The checker compares exact bytes and full words, not only an exit status.
No guest disk/network, user-controlled input, operating system, or hosted C
library participates; the test neither executes the generated ELF as a Linux
process nor attaches a physical disk.

The guest bootstrap, loader, model boundaries and hardware setup are outside
Rable's source proof. A successful observed run demonstrates this one exact
guest harness and fixed verified object, not general boot correctness,
hardware equivalence, or a full no-OS Rable runtime. The exact controlled fixture has been observed, but this test deliberately
remains opt-in and does not change mandatory hosted CI.
