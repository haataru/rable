"""Check elapsed and active tick composition with an independent oracle."""

import ctypes
from itertools import combinations_with_replacement, product
import random
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def oracle(previous, current, last, start, stop):
    elapsed = (current - previous) % (last + 1)
    active = max(0, min(stop, elapsed) - start)
    return elapsed, active, elapsed - active


def report():
    samples = [(250, 10, 255, 2, 12), (10, 18, 255, 5, 20),
               (18, 18, 255, 0, 4), (18, 24, 255, 2, 2)]
    periods = [oracle(*sample) for sample in samples]
    active = [p[1] for p in periods]
    elapsed = sum(p[0] for p in periods)
    assert sum(p[2] for p in periods) == elapsed - sum(active)
    # Construct bytes rather than duplicating the Rable arithmetic.
    fields = bytes([sum(active), max(active), min(active), len(active)])
    print(int.from_bytes(fields + elapsed.to_bytes(4, "little"), "little"))


def check_native(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 6
    entry.restype = ScalarResult
    total = 0

    def check(sample):
        nonlocal total
        for index, expected in enumerate(oracle(*sample)):
            observed = entry(*sample, index)
            if (observed.status, observed.value) != (0, expected):
                raise AssertionError((sample, index, expected, observed.status, observed.value))
        total += 1

    for last in range(8):
        for previous, current in product(range(last + 1), repeat=2):
            for start, stop in combinations_with_replacement(range(last + 3), 2):
                check((previous, current, last, start, stop))

    rng = random.Random(2310)
    maximum = (1 << 64) - 1
    for last in (255, (1 << 32) - 1, (1 << 63), maximum):
        edges = [0, 1, last // 2, last - 1, last]
        for previous, current in product(edges, repeat=2):
            for start, stop in combinations_with_replacement(edges + [maximum], 2):
                check((previous, current, last, start, stop))
        for _ in range(100):
            start, stop = sorted(rng.randrange(maximum + 1) for _ in range(2))
            check((rng.randrange(last + 1), rng.randrange(last + 1), last, start, stop))
    print(f"PASS {total} observations ({total * 3} full-width native fields)")


if __name__ == "__main__":
    if sys.argv[1] == "--report":
        report()
    else:
        check_native(sys.argv[1])
