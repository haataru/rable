"""Check the real scalar ABI against ring arithmetic using Python integers."""

import ctypes
import random
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def main(library):
    entry = ctypes.CDLL(library).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 3
    entry.restype = ScalarResult
    cases = 0

    def check(previous, current, last):
        nonlocal cases
        expected = (current - previous) % (last + 1)
        result = entry(previous, current, last)
        if (result.status, result.value) != (0, expected):
            raise AssertionError((previous, current, last, expected, result.status, result.value))
        cases += 1

    for last in range(32):
        for previous in range(last + 1):
            for current in range(last + 1):
                check(previous, current, last)

    rng = random.Random(4321)
    maximum = (1 << 64) - 1
    for last in ((1 << 32) - 1, (1 << 63), maximum - 1, maximum):
        edges = [0, 1, last // 2, last // 2 + 1, last - 1, last]
        for previous in edges:
            for current in edges:
                check(previous, current, last)
        for _ in range(300):
            check(rng.randrange(last + 1), rng.randrange(last + 1), last)
    print(f"PASS {cases} full-width native counter results")


def check_word(width, library):
    entry = ctypes.CDLL(library).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 2
    entry.restype = ScalarResult
    modulus = 1 << width
    rng = random.Random(5800 + width)
    if width == 8:
        pairs = ((a, b) for a in range(modulus) for b in range(modulus))
    else:
        edges = [0, 1, modulus // 2 - 1, modulus // 2, modulus - 2, modulus - 1]
        pairs = [(a, b) for a in edges for b in edges]
        pairs.extend((rng.randrange(modulus), rng.randrange(modulus)) for _ in range(512))
    count = 0
    for a, b in pairs:
        actual = entry(a, b)
        expected = (b - a) % modulus
        if (actual.status, actual.value) != (0, expected):
            raise AssertionError((width, a, b, expected, actual.status, actual.value))
        count += 1
    print(f"PASS {count} u{width} register deltas via native ABI")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        main(sys.argv[1])
    else:
        check_word(int(sys.argv[1]), sys.argv[2])
