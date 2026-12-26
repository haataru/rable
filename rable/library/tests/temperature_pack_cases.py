"""Native pure Rable byte-prefix codec against Python's little-endian oracle."""
import ctypes
import random
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def main(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 4
    entry.restype = NativeResult
    cases = fields = 0

    def check(source, used):
        nonlocal cases, fields
        assert len(source) == 16
        lo = int.from_bytes(source[:8], "little")
        hi = int.from_bytes(source[8:], "little")
        # No overflow can accidentally transport a valid truncated line.
        canonical = bytes(16) if used > 16 else source[:used].ljust(16, b"\0")
        expected = (int.from_bytes(canonical[:8], "little"),
                    int.from_bytes(canonical[8:], "little"), used, int(used > 16),
                    *canonical)
        for field, value in enumerate(expected):
            got = entry(lo, hi, used, field)
            if (got.status, got.value) != (0, value):
                raise AssertionError((source.hex(), used, field, value, got.status, got.value))
            fields += 1
        cases += 1

    # Every byte value at every position, immediately inside and outside
    # the active prefix. Other source bytes are nonzero and asymmetric.
    for position in range(16):
        for value in range(256):
            pattern = bytearray((i * 19 + 7) % 256 for i in range(16))
            pattern[position] = value
            check(pattern, position)
            check(pattern, position + 1)

    for pattern in [bytes(16), bytes([255]) * 16, bytes(range(16)),
                    bytes(reversed(range(16))), b"91 92".ljust(16, b"9")]:
        for used in [*range(17), 17, 18, 255, 2**64 - 1]:
            check(pattern, used)

    rng = random.Random(9019)
    for _ in range(500):
        pattern = bytes(rng.randrange(256) for _ in range(16))
        used = rng.choice([*range(17), 17, 2**64 - 1])
        check(pattern, used)

    print(f"PASS: {cases} native byte-prefix cases; {fields} exact word/length/flag/decoded-byte fields")


if __name__ == "__main__":
    main(sys.argv[1])
