"""Native const-generic receiver specialization through an imported method."""

from bisect import bisect_left, bisect_right
import ctypes
from itertools import combinations_with_replacement
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def main(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 5
    entry.restype = ScalarResult
    maximum = (1 << 64) - 1
    edges = [0, 1, (1 << 63), maximum - 1, maximum]
    fields = 0
    for a, b in combinations_with_replacement(edges, 2):
        data = (0, 0, a, a, b, b, maximum, maximum)
        for used in range(9):
            active = data[:used]
            for needle in edges:
                expected = (bisect_left(active, needle), bisect_right(active, needle),
                            active.count(needle))
                for field, want in enumerate(expected):
                    got = entry(a, b, used, needle, field)
                    if (got.status, got.value) != (0, want):
                        raise AssertionError((data, used, needle, field, want,
                                              got.status, got.value))
                    fields += 1
    print(f"PASS {fields} full-width native sorted-method fields")


if __name__ == "__main__":
    main(sys.argv[1])
