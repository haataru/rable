"""Check full native u64 results against lengths of atomic endpoint segments."""

import ctypes
from itertools import combinations_with_replacement, product
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def oracle(start, stop, lo, hi):
    # Sort breakpoints; each adjacent segment lies wholly in one region.
    edges = sorted({start, stop, lo, hi})
    counts = [0, 0, 0]
    for left, right in zip(edges, edges[1:]):
        if start <= left < stop:
            side = 0 if left < lo else 1 if left < hi else 2
            counts[side] += right - left
    return counts


def main(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 5
    entry.restype = ScalarResult
    high = (1 << 64) - 1
    cases = set()
    for points in (range(6), range(high - 5, high + 1),
                   [0, 1, high // 2, high // 2 + 1, high - 1, high]):
        intervals = list(combinations_with_replacement(points, 2))
        cases.update(product(intervals, repeat=2))
    for (a, b), (c, d) in sorted(cases):
        for index, count in enumerate(oracle(a, b, c, d)):
            out = entry(a, b, c, d, index)
            if (out.status, out.value) != (0, count):
                raise AssertionError(((a, b), (c, d), index, out.status, out.value, count))
    print(f"PASS {len(cases)} interval pairs, {len(cases) * 3} full-width native results")


if __name__ == "__main__":
    main(sys.argv[1])
