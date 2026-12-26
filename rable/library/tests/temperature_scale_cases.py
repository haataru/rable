"""Compare the Rable scalar ABI against exact rational rounding over all i16."""
import ctypes
from fractions import Fraction
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def check(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 3
    entry.restype = NativeResult
    for x in range(-32768, 32768):
        for from_f, exact, denominator in (
            (False, Fraction(9, 5) * x + 320, 5),
            (True, Fraction(5, 9) * (x - 320), 9),
        ):
            # Both denominators are odd, so ties cannot occur.
            nearest = round(exact)
            residual = (exact - nearest) * denominator
            assert residual.denominator == 1
            for field, expected in enumerate((nearest, int(residual))):
                out = entry(x, from_f, field)
                if (out.status, out.value - 65536) != (0, expected):
                    raise AssertionError((x, from_f, field, out.status, out.value, expected))
    print("PASS all 65536 i16 readings in both directions: 262144 native field values")


if __name__ == "__main__":
    check(sys.argv[1])
