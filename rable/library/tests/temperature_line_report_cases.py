"""Independent ASCII presentation oracle for bounded-line protocol codes."""
import ctypes
import random
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


LINES = {
    0: b"clear\n",
    1: b"below 0\n", 2: b"above 0\n",
    3: b"below 1\n", 4: b"above 1\n",
    5: b"below 2\n", 6: b"above 2\n",
    40001: b"malformed\n",
    40002: b"out of range\n",
    40003: b"invalid count\n",
    40004: b"line too long\n",
    50001: b"empty eof\n",
    50002: b"read error\n",
}
INVALID = b"invalid status\n"


def entry(path, arity):
    func = ctypes.CDLL(path).rable_entry_scalar
    func.argtypes = [ctypes.c_uint64] * arity
    func.restype = NativeResult
    return func


def check_fields(func, args, line, known):
    expect = (*line.ljust(16, b"\0"), len(line), int(known))
    for field, value in enumerate(expect):
        result = func(*args, field)
        if (result.status, result.value) != (0, value):
            raise AssertionError((args, line, field, value, result.status, result.value))
    return len(expect)


def main(code_path, parser_path):
    formatter = entry(code_path, 2)
    rng = random.Random(261226)
    invalid = {7, 8, 9, 255, 40000, 40005, 49999, 50000, 50003, 65535, 2**64 - 1}
    invalid.update(rng.getrandbits(64) for _ in range(512))
    invalid.difference_update(LINES)
    direct_fields = sum(check_fields(formatter, (code,), line, True) for code, line in LINES.items())
    invalid_fields = sum(check_fields(formatter, (code,), INVALID, False) for code in sorted(invalid))
    # Actual Rable line parsing and assessment, with literal independent
    # expected report bytes; bytes beyond the active prefix are junk padding.
    parser = entry(parser_path, 4)
    cases = [
        (b"", 0, 0), (b"20 80", 5, 0), (b"0 1", 3, 1),
        (b"91 92", 5, 2), (b"20 1 2", 6, 3),
        (b"20 91 92", 8, 4), (b"20 80 1 2", 9, 5),
        (b"20 80 91 92", 11, 6), (b"x", 1, 40001),
        (b"32768", 5, 40002), (b"1 2 3 4 5", 9, 40003),
        (b" " * 16, 17, 40004), (b"9" * 16, 2**64-1, 40004),
        (b"1\x002", 3, 40001),
    ]
    parsed_fields = 0
    for data, used, code in cases:
        for junk in [0, 255]:
            raw = data.ljust(16, bytes([junk]))
            args = (int.from_bytes(raw[:8], "little"), int.from_bytes(raw[8:], "little"), used)
            parsed_fields += check_fields(parser, args, LINES[code], True)
    print(f"PASS {len(LINES)} recognized codes / {direct_fields} native fields; "
          f"{len(invalid)} unsupported codes / {invalid_fields} fields; "
          f"{len(cases)*2} parsed report cases / {parsed_fields} fields")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
