"""Independent differential checks for the native bounded decimal API."""
import ctypes
import random
import sys
from pathlib import Path


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def load(path, count):
    entry = ctypes.CDLL(str(path)).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * count
    entry.restype = ScalarResult
    return entry


def invoke(entry, *values):
    result = entry(*values)
    assert result.status == 0, (values, result.status)
    return result.value


MAX = 2**64 - 1


def expected(data):
    if not data:
        return (1, 0)
    if len(data) > 20:
        return (2, 0)
    if not data.isdigit():
        return (3, 0)
    number = int(data)
    if number > MAX:
        return (4, 0)
    return (0, number)


def main(root):
    parse = load(root / "parse_probe.so", 5)
    fmt = load(root / "format_probe.so", 2)
    randomizer = random.Random(1729)
    values = {0, 1, MAX, MAX - 1}
    for i in range(1, 20):
        values.update((10**i - 1, 10**i, 10**i + 1))
    values.update(randomizer.getrandbits(64) for _ in range(2048))

    cases = {b"", b" ", b"0", b"00", b"+42", b"-1",
             b"18446744073709551615", b"18446744073709551616",
             b"184467440737095516150", b"99999999999999999999",
             b"9999999999999999999x", b"0" * 20, b"0" * 21}
    for value in sorted(values):
        literal = str(value).encode("ascii")
        fixed = literal.rjust(20, b"0")
        assert bytes(invoke(fmt, value, i) for i in range(20)) == fixed
        cases.update((literal, fixed))
        if len(literal) < 20:
            cases.add(b"0" + literal)
    for position in range(20):
        for byte in range(256):
            sample = bytearray(b"18446744073709551615")
            sample[position] = byte
            cases.add(bytes(sample))
    for length in range(25):
        for _ in range(32):
            cases.add(bytes(randomizer.randrange(256) for _ in range(length)))
        cases.add(b"8" * length)
    for case in sorted(cases):
        padded = case.ljust(24, b"\0")
        words = [int.from_bytes(padded[i:i+8], "little") for i in (0, 8, 16)]
        error = invoke(parse, *words, len(case), 1)
        value = invoke(parse, *words, len(case), 0)
        assert (error, value) == expected(case), (case, error, value, expected(case))
    print(f"Native decimal checks: {len(cases)} parses, {len(values)} fixed-width formats.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
