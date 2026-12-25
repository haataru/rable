"""Check ordinary native summaries against independent integer/list arithmetic."""

import ctypes
from itertools import product
import random
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


LIMIT = (1 << 64) - 1


def entry_point(path, arity):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * arity
    entry.restype = ScalarResult
    return entry


def check(entry, args, expected):
    for index, value in enumerate(expected):
        observed = entry(*args, index)
        if (observed.status, observed.value) != (0, value):
            raise AssertionError((args, index, value, observed.status, observed.value))


def summary(values):
    return [len(values), sum(values), min(values, default=0), max(values, default=0)]


def main(append_path, batch_path):
    append = entry_point(append_path, 6)
    batch = entry_point(batch_path, 5)
    rng = random.Random(1996)
    count = 0
    for _ in range(500):
        initial = [rng.randrange(1 << 60) for _ in range(rng.randrange(9))]
        new = rng.randrange(1 << 64)
        candidate = summary(initial + [new])
        old = summary(initial)
        accepted = candidate[1] <= LIMIT
        check(append, [*old, new], [int(accepted), *(candidate if accepted else old)])
        count += 1

    # Synthetic summaries of all-zero observations exercise the count limit
    # without storing a prohibitive number of samples.
    for n in (0, 1, LIMIT - 1, LIMIT):
        for value in (0, 1, LIMIT):
            old = [n, 0, 0, 0]
            accepted = n < LIMIT
            candidate = [n + 1, value, 0 if n else value, value]
            check(append, [*old, value], [int(accepted), *(candidate if accepted else old)])
            count += 1

    edges = [0, 1, 2, LIMIT // 4, LIMIT // 2, LIMIT - 1, LIMIT]
    for values in product(edges, repeat=4):
        state = summary(values)
        expected = [1, *state] if state[1] <= LIMIT else [0] * 5
        check(batch, values, expected)
        count += 1
    print(f"PASS {count} independent summary cases ({count * 5} full-width native fields)")


if __name__ == "__main__":
    main(*sys.argv[1:])
