"""Compare the Rable scalar ABI with the first empirical-CDF threshold crossing."""

import ctypes
from fractions import Fraction
from itertools import combinations_with_replacement
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def main(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 5
    entry.restype = ScalarResult
    maximum = (1 << 64) - 1
    count = 0
    for a, b in combinations_with_replacement((0, 1, (1 << 63), maximum - 1, maximum), 2):
        data = (0, 0, a, a, b, b, maximum, maximum)
        for size in range(1, len(data) + 1):
            cdf = [Fraction(i + 1, size) for i in range(size)]
            for percent in range(1, 101):
                threshold = Fraction(percent, 100)
                index = next(i for i, fraction in enumerate(cdf) if fraction >= threshold)
                for field, want in enumerate((index, data[index])):
                    got = entry(a, b, size, percent, field)
                    if (got.status, got.value) != (0, want):
                        raise AssertionError((data, size, percent, field, want, got.status, got.value))
                    count += 1
    print(f"PASS {count} full-width native percentile fields")


if __name__ == "__main__":
    main(sys.argv[1])
