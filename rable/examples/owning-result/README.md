# Consuming UTF-8 Result

The proposed [owning Result profile](../../docs/owning-result-profile.md)
selects an exclusive String or byte-buffer payload without a new allocation.
This example is an acceptance fixture for the separate checked conversion
and immediate exhaustive match route.

A single read yields one arbitrary octet. A positive ASCII byte (including
NUL) is a valid one-byte UTF-8 sequence; a high byte is not a complete
encoding. The program pre-reserves one owner, appends the received byte,
and calls string_try_from_utf8. On Ok it reads the Text payload through
its checked byte interface; on Err it reads the unchanged byte owner.
Each branch checks both initialized length and the original byte, then
consumes the payload exactly once. A mismatch would return 99, which
the postcondition excludes. No output is written.

| Exit | Meaning |
| ---: | --- |
| 1 | Received one valid ASCII byte, Text payload checked and dropped |
| 2 | Received one invalid standalone UTF-8 byte, original Bytes payload checked and dropped |
| 3 | EOF before a data byte |
| 4 | Ordinary input error |
| 5 | Reserve denial; no input consumed |

A companion direct-match example exercises the empty sentinel as a valid
Text owner without a mapping, and uses reversed arm order.

With an integrated compiler supporting the consuming Result route, run:

~~~sh
bash rable/tests/integration/check-owning-result-source.sh /absolute/path/to/rable validate
~~~

The harness checks static Linux x86-64 ELF shape, one native reserve,
one input call and one UTF-8 query in the positive-bound caller. Both
payload variants run under an address-space limit that cannot fit a
second full 1 MiB allocation; an even tighter limit exercises ordinary
denial before input. The Python oracle checks all 256 individual byte
values, exact input cursor (surplus left unread), EOF/error and empty
sentinel behavior. Native observations are finite and are not a proof of
arbitrary generic sums or a complete String API.

Eleven generated near misses must be rejected before publication:
old owner use, incomplete match, wrong payload type, wrong byte index,
wrong or omitted cleanup, raw mutation of Text, duplicate use,
copying or escaping the wrapper, and a false exit contract. In addition
to static ownership checks, a reachable out-of-bounds payload access and
exclusion of the Err outcome must be refuted by proof.

This is a linear consuming Result slice, not general owning aggregate
construction, wrapper storage, implicit drops or a complete language
generic-Result implementation.
