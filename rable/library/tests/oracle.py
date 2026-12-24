"""Differential checks against Python's decimal and strict UTF-8 decoders."""

import ctypes
import itertools
from pathlib import Path
import sys


class ScalarResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def load_entry(path):
    entry = ctypes.CDLL(str(path)).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 5
    entry.restype = ScalarResult
    return entry


def check(entry, data, expected):
    result = entry(*data.ljust(4, b"\0"), len(data))
    if (result.status, result.value) != (0, expected):
        raise AssertionError((data.hex(), expected, result.status, result.value))


def decimal_value(data):
    if not data:
        return 257  # Empty
    if len(data) > 3:
        return 258  # TooLong
    if not data.isdigit():
        return 259  # NotDigit
    value = int(data)
    return 260 if value > 255 else value


def utf8_prefix(data):
    try:
        data.decode("utf-8", errors="strict")
    except UnicodeDecodeError as error:
        return error.start
    return len(data)


def main(root):
    decimal = load_entry(root / "decimal.so")
    utf8 = load_entry(root / "utf8.so")
    decimal_count = 0
    utf8_count = 0
    # Every empty/one-/two-byte input, including all ASCII + continuation pairs.
    for n in range(3):
        for case in itertools.product(range(256), repeat=n):
            data = bytes(case)
            check(decimal, data, decimal_value(data))
            check(utf8, data, utf8_prefix(data))
            decimal_count += 1
            utf8_count += 1
    # Every three-digit field; nearby nondigits; high bytes; oversize inputs.
    for n, alphabet in [(3, b"/0123456789:\x00\x80\xff"), (4, b"09x\xfa")]:
        for case in itertools.product(alphabet, repeat=n):
            data = bytes(case)
            check(decimal, data, decimal_value(data))
            decimal_count += 1

    # Across all four positions, probe both sides of UTF-8 class boundaries.
    # Includes forbidden starts, overlongs, surrogates, and values > U+10FFFF.
    edges = [0, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1,
             0xc2, 0xdf, 0xe0, 0xe1, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1,
             0xf3, 0xf4, 0xf5, 0xff]
    for n in (3, 4):
        for case in itertools.product(edges, repeat=n):
            data = bytes(case)
            check(utf8, data, utf8_prefix(data))
            utf8_count += 1
    # Every Unicode scalar, including noncharacters (which are legal UTF-8).
    for cp in range(0x110000):
        if 0xd800 <= cp <= 0xdfff:
            continue
        data = chr(cp).encode("utf-8")
        check(utf8, data, len(data))
        utf8_count += 1
    print(f"Native differential checks: {decimal_count} decimal, {utf8_count} UTF-8.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
