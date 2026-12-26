"""Independent supplied framing -> full code, compact code, and packed text."""
import ctypes
import random
import sys

sys.dont_write_bytecode = True
from bounded_line_stdio_cases import corpus, oracle, self_test

MAPPING = {
    0: (0, b"clear\n"),
    1: (1, b"below 0\n"), 2: (2, b"above 0\n"),
    3: (3, b"below 1\n"), 4: (4, b"above 1\n"),
    5: (5, b"below 2\n"), 6: (6, b"above 2\n"),
    40001: (64, b"malformed\n"),
    40002: (65, b"out of range\n"),
    40003: (66, b"invalid count\n"),
    40004: (67, b"line too long\n"),
    50001: (80, b"empty eof\n"),
    50002: (81, b"read error\n"),
}
KINDS = {"lf": 0, "partial_eof": 1, "empty_eof": 2, "overlong": 3, "read_error": 4}


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def entry(path, arity):
    func = ctypes.CDLL(path).rable_entry_scalar
    func.argtypes = [ctypes.c_uint64] * arity
    func.restype = NativeResult
    return func


def check_fields(func, args, code):
    known = code in MAPPING
    compact, line = MAPPING.get(code, (255, b"invalid status\n"))
    padded = line.ljust(16, b"\0")
    expected = (code, compact, len(line), int(known),
                int.from_bytes(padded[:8], "little"),
                int.from_bytes(padded[8:], "little"), *padded)
    for selector, value in enumerate(expected):
        actual = func(*args, selector)
        assert (actual.status, actual.value) == (0, value), (
            args, selector, code, value, actual.status, actual.value)
    return len(expected)


def main(completed_path, compact_path):
    completed = entry(completed_path, 5)
    compact = entry(compact_path, 2)
    cases = corpus()
    self_test(cases)
    completed_fields = 0
    seen = set()
    for case in cases:
        event = oracle(case)
        code = event.status
        if code is None:
            code = 50001 if event.kind == "empty_eof" else 50002
        seen.add(code)
        completed_fields += check_fields(
            completed, (event.lo, event.hi, event.used, KINDS[event.kind]), code)
    assert seen == set(MAPPING)

    # The symbolic observation domain intentionally permits arbitrary packed
    # words. Terminal empty EOF, read-error and overflow status must remain
    # independent of their contents (even words containing malformed bytes).
    rng = random.Random(261229)
    ignored_fields = 0
    for _ in range(32):
        lo, hi = rng.getrandbits(64), rng.getrandbits(64)
        ignored_fields += check_fields(completed, (lo, hi, 0, 2), 50001)
        ignored_fields += check_fields(completed, (lo, hi, rng.randrange(17), 4), 50002)
        ignored_fields += check_fields(completed, (lo, hi, 16, 3), 40004)

    # Every u8 compact value; recognized inverse must retain exact status and
    # text, unsupported inputs must report the canonical unrecognized full
    # code and compact 255, never clear.
    inverse = {small: full for full, (small, _) in MAPPING.items()}
    compact_fields = sum(check_fields(compact, (code,), inverse.get(code, 255))
                         for code in range(256))
    print(f"PASS {len(cases)} supplied framing cases / {completed_fields} exact native fields; "
          f"96 ignored-terminal-word cases / {ignored_fields} fields; "
          f"all 256 compact values / {compact_fields} fields")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
