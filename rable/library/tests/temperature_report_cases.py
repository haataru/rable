"""Independent literal report oracle for every admitted assessment status."""
import ctypes
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def check(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 2
    entry.restype = NativeResult
    lines = (
        b"clear\n",
        b"below 0\n", b"above 0\n",
        b"below 1\n", b"above 1\n",
        b"below 2\n", b"above 2\n",
        b"invalid count\n", b"inverted band\n",
    )
    for code, line in enumerate(lines):
        for field, expected in enumerate((*line.ljust(14, b"\x00"), len(line))):
            actual = entry(code, field)
            assert (actual.status, actual.value) == (0, expected), (code, field, actual.status, actual.value, expected)
    # The probe itself checks the precondition before calling the formatter.
    for code in (9, 255, (1 << 64) - 1):
        for field in (0, 13, 14):
            actual = entry(code, field)
            assert (actual.status, actual.value) == (0, 255), (code, field, actual.status, actual.value)
    print("PASS all nine status lines: 135 native byte/length observations; 9 rejected probe observations")


if __name__ == "__main__":
    check(sys.argv[1])
