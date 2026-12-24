# Source library

These are ordinary Rable modules, not host-language intrinsics. No package
registry or implicit prelude is required. Copy `outcome.rb` and the `text/`
directory next to your crate root; declare `mod outcome; mod text;` and import
the functions you use. The [decimal](decimal_example.rb) and [UTF-8](utf8_example.rb)
clients show the complete setup. The compiler's existing limit on shared-slice
extent applies. No function allocates, performs I/O, or requires a valid
encoding at entry.

| Function | Contract |
| --- | --- |
| `decimal_octet(&[u8]) -> Result<u8,u8>` | Accept one to three ASCII digits, including leading zeroes, with decimal value at most 255. Zero bytes yield `EMPTY`; four or more yield `TOO_LONG` even if nondigits are present. For admitted lengths, a nondigit yields `NOT_DIGIT` before overflow is considered; an all-digit value above 255 yields `OVERFLOW`. Only a successful result contains the value. No trimming, signs, or Unicode digits. |
| `utf8_width_at(&[u8], i: u64) -> u64` | Decode the first scalar beginning **at** byte offset `i`. Yield its width (1–4) or 0 for an invalid start, invalid continuation, missing tail, or out-of-range offset. Overlong encodings, surrogates and scalars above U+10FFFF are rejected; embedded NUL, BOM and noncharacters are legal. Bytes before the offset are not inspected. |
| `utf8_valid_up_to(&[u8]) -> u64` | Scan scalar boundaries. Returns the first invalid **sequence start**, not the index of the offending continuation, or the input length when well-formed. A truncated final sequence is invalid. No normalization, grapheme counting or lossy replacement. |

Rable checks the decimal success values and exact error conditions for every
admitted input. For UTF-8 it checks the exact byte-range predicates for each
width, all array accesses, and that scanning terminates at the slice length or
a non-ASCII byte within the slice. The whole-scanner postcondition is **not**
a theorem of equivalence to Unicode's decoder. The [native differential
tests](tests/oracle.py) separately exercise the scan against Python's strict
decoder and check every valid scalar encoding; they do not exhaust all byte
strings. The ELF/model comparison is on the concrete clients, not a proof of
the native backend.

On x86-64 Linux, using the repository's pinned solver and built CLI, run
`bash src/scripts/check-stdlib-text.sh` from the repository root. Supply the
absolute path to the CLI as the first argument to test another build. The
harness checks downstream source imports, compiles and executes both clients,
requires two false claims to be refuted, and calls native objects via the
checked scalar ABI. Python and the system C linker are test tools only.

The [owned collection and file API proposal](../docs/stdlib-owned-api.md)
describes planned behavior; it is not implemented by these borrowed APIs.
