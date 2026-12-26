"""Check closed-value queries using linear comparisons, independent of binary search."""

import ctypes
from itertools import combinations_with_replacement, product
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def check(path, signed):
    scalar = ctypes.c_int64 if signed else ctypes.c_uint64
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [scalar, scalar, ctypes.c_uint64, scalar, scalar, ctypes.c_uint64]
    entry.restype = ScalarResult
    maximum = (1 << 64) - 1
    values = (-(1 << 63), -7, -1, 0, 1, (1 << 63) - 1) if signed else (
        0, 1, 7, (1 << 63), maximum - 1, maximum
    )
    thresholds = sorted({*values, 2, 6})
    queries = 0
    for a, b in combinations_with_replacement(values, 2):
        for size in range(9):
            prefix = ([a] * 3 + [b] * 5)[:size]
            for low, high in product(thresholds, repeat=2):
                if low > high:
                    fields = (0, maximum, maximum, maximum)
                else:
                    first = sum(x < low for x in prefix)
                    hits = sum(low <= x <= high for x in prefix)
                    fields = (1, first, first + hits, hits)
                for field, expected in enumerate(fields):
                    got = entry(a, b, size, low, high, field)
                    assert (got.status, got.value) == (0, expected), (
                        signed, prefix, low, high, field, expected, got.status, got.value
                    )
                queries += 1
    return queries


if __name__ == "__main__":
    n = check(sys.argv[1], True) + check(sys.argv[2], False)
    print(f"PASS {n} closed queries, {4 * n} full-width native fields")
