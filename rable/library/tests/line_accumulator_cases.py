"""Independently compare native transitions and a byte-string line model."""
import ctypes
import random
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def check(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 6
    entry.restype = NativeResult
    steps = 0

    def observe(prefix, overlong, byte):
        nonlocal steps
        padded = prefix.ljust(16, b"\0")
        words = (int.from_bytes(padded[:8], "little"), int.from_bytes(padded[8:], "little"))
        actual = []
        for field in range(19):
            v = entry(*words, len(prefix), overlong, byte, field)
            assert v.status == 0, (prefix, overlong, byte, field, v.status)
            actual.append(v.value)
        steps += 1
        return tuple(actual)

    def expected(full, byte):
        ready = byte == 10 or (byte == 256 and bool(full))
        if byte not in (10, 256):
            full += bytes([byte])
        return (*full[:16].ljust(16, b"\0"), min(len(full), 16), int(len(full) > 16), int(ready))

    # Every incoming byte and EOF at every possible buffered length, including
    # already-overlong state, embedded NUL, high octets and CR.
    bank = bytes([0, 13, 45, 50, 255, 32, 127, 9] * 3)
    for n in range(18):
        full = bank[:n]
        for byte in range(257):
            got = observe(full[:16], len(full) > 16, byte)
            want = expected(full, byte)
            assert got == want, (full, byte, got, want)

    # Reuse actual returned state across multiple lines. The caller consumes
    # and explicitly resets on ready rather than losing the completed prefix.
    rng = random.Random(8675309)
    streams = [
        b"", b"\n", b"\n\n", b"91 92\n42\n\n-7", b"a"*16+b"\n",
        b"a"*17+b"\n42\n", b"a"*33, b"\r\n\x00\xff\nlast",
    ]
    streams += [bytes(rng.choice((0, 10, 13, 48, 57, 255)) for _ in range(200)) for _ in range(8)]
    for stream in streams:
        prefix, overlong, full = b"", False, b""
        emitted = []
        for byte in (*stream, 256):
            got = observe(prefix, overlong, byte)
            want = expected(full, byte)
            assert got == want, (stream, full, byte, got, want)
            prefix = bytes(got[:got[16]])
            overlong = bool(got[17])
            if byte not in (10, 256):
                full += bytes([byte])
            if got[18]:
                emitted.append((prefix, overlong))
                prefix, overlong, full = b"", False, b""
        lines = stream.split(b"\n")
        if lines[-1] == b"":
            lines.pop()
        assert emitted == [(x[:16], len(x) > 16) for x in lines], (stream, emitted)

    print(f"PASS {steps} native line transitions, {steps*19} field observations")


if __name__ == "__main__":
    check(sys.argv[1])
