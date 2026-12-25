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


if __name__ == "__main__":
    main(sys.argv[1])
