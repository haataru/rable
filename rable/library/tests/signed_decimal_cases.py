"""Check every signed 16-bit decimal representation against Python integers."""

import ctypes
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def check(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 2
    entry.restype = NativeResult
    for value in range(-32768, 32768):
        expected = str(value).encode("ascii")
        padded = expected.ljust(6, b"\x00")
        for field, byte in enumerate((*padded, len(expected))):
            actual = entry(value, field)
            if (actual.status, actual.value) != (0, byte):
                raise AssertionError((value, field, actual.status, actual.value, byte))
    print("PASS 65536 signed i16 values, 458752 native byte/length observations")


if __name__ == "__main__":
    check(sys.argv[1])
