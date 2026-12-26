"""Independent unbounded-integer oracle for checked size rounding."""

import ctypes
import random
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def main(paths):
    entries = []
    for path in paths:
        entry = ctypes.CDLL(path).rable_entry_scalar
        entry.argtypes = [ctypes.c_uint64] * 2
        entry.restype = ScalarResult
        entries.append(entry)

    maximum = (1 << 64) - 1
    count = 0

    def check(size, unit):
        nonlocal count
        if unit == 0:
            expected = (0, 0, 0)
        else:
            quotient, remainder = divmod(size, unit)
            units = quotient + bool(remainder)
            mathematical = units * unit
            success = mathematical <= maximum
            expected = (units, mathematical if success else 0, int(success))
        results = [entry(size, unit) for entry in entries]
        actual = tuple(r.value for r in results)
        if any(r.status != 0 for r in results) or actual != expected:
            raise AssertionError((size, unit, expected, actual,
                                  tuple(r.status for r in results)))
        count += 1

    # Every pair of small unsigned sizes and counts, including zero rejection.
    for unit in range(256):
        for size in range(256):
            check(size, unit)

    # Examine rounding transitions on both sides of successive multiples and
    # the last representable multiple, including a one-byte granule and
    # granules large enough to have at most one nonzero representable multiple.
    granules = (1, 2, 3, 7, 31, 32, 63, 512, 4096,
                (1 << 32) - 1, 1 << 32, (1 << 63) - 1, 1 << 63,
                (1 << 63) + 1, maximum - 1, maximum)
    for unit in granules:
        points = {0, 1, maximum - 1, maximum}
        for multiple in (0, 1, 2, 3, maximum // unit - 1, maximum // unit):
            for delta in (-1, 0, 1):
                size = multiple * unit + delta
                if 0 <= size <= maximum:
                    points.add(size)
        for size in sorted(points):
            check(size, unit)

    rng = random.Random(57090)
    for _ in range(1024):
        check(rng.getrandbits(64), rng.getrandbits(64))
    for _ in range(1024):
        check(rng.getrandbits(64), rng.randint(1, 4096))
    print(f"PASS {count} size/unit pairs; {count * len(entries)} native scalar fields")


if __name__ == "__main__":
    main(sys.argv[1:])
