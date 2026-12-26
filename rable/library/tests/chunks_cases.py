"""Cross-check every native field using Python integers, not u64 arithmetic."""

import ctypes
from itertools import combinations_with_replacement, product
from random import Random
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def oracle(domain, request, unit):
    a, b = domain
    c, d = request
    # The median is the clamped position, including the canonical empty case.
    lo, hi = sorted((a, b, c))[1], sorted((a, b, d))[1]
    if lo == hi:
        return lo, hi, 0, 0, 0
    # On small intervals, enumerate selected positions and the chunks that
    # actually contain them. This is independent of endpoint rounding.
    if b - a <= 32:
        selected = {position // unit for position in range(a, b) if c <= position < d}
        return lo, hi, min(selected), max(selected) + 1, len(selected)
    # Large intervals need no enumeration: first and last included positions
    # determine inclusive chunk numbers, even when past * unit exceeds u64.
    first, last = lo // unit, (hi - 1) // unit
    return lo, hi, first, last + 1, last - first + 1


def main(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 6
    entry.restype = ScalarResult
    high = (1 << 64) - 1
    cases = set()
    for points in (range(8), range(high - 7, high + 1),
                   [0, 1, 2, high // 2, high // 2 + 1, high - 1, high]):
        intervals = list(combinations_with_replacement(points, 2))
        cases.update(product(intervals, intervals, (1, 2, 3, 4, 7, 8, 4096, high - 1, high)))
    # Probe internal boundaries for varied positive unit sizes.
    for unit in (1, 2, 3, 7, 64, 4096, (1 << 32) + 1, high // 3, high - 1, high):
        for boundary in (unit, (high // unit) * unit):
            points = sorted({0, max(0, boundary - 1), boundary, min(high, boundary + 1), high})
            for window in combinations_with_replacement(points, 2):
                cases.add(((0, high), window, unit))
    rng = Random(82)
    for _ in range(512):
        endpoints = [rng.getrandbits(64) for _ in range(4)]
        cases.add((tuple(sorted(endpoints[:2])), tuple(sorted(endpoints[2:])), rng.randrange(1, high + 1)))
    for domain, request, unit in sorted(cases):
        for field, expected in enumerate(oracle(domain, request, unit)):
            out = entry(*domain, *request, unit, field)
            if (out.status, out.value) != (0, expected):
                raise AssertionError((domain, request, unit, field, out.status, out.value, expected))
    print(f"PASS {len(cases)} chunk covers, {5 * len(cases)} full-width native results")


if __name__ == "__main__":
    main(sys.argv[1])
