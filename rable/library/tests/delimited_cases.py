"""Native const-generic framing vs independent delimiter-separated bytes."""
import ctypes
import random
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def check(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 8
    entry.restype = NativeResult
    steps, fields = 0, 0

    def observe(cap, prefix, overlong, delimiter, op):
        nonlocal steps, fields
        assert len(prefix) <= cap
        raw = prefix.ljust(16, b"\0")
        words = (int.from_bytes(raw[:8], "little"), int.from_bytes(raw[8:], "little"))
        actual = []
        for field in range(cap + 4):
            got = entry(cap, *words, len(prefix), overlong, delimiter, op, field)
            assert got.status == 0, (cap, prefix, delimiter, op, field, got.status)
            actual.append(got.value)
        steps += 1
        fields += len(actual)
        return tuple(actual)

    def state(cap, full, delimiter, ready):
        return (*full[:cap].ljust(cap, b"\0"), min(cap, len(full)),
                int(len(full) > cap), int(ready), delimiter)

    def expected(cap, full, delimiter, op):
        ready = op == delimiter or (op == 256 and bool(full))
        if op not in (delimiter, 256):
            full += bytes([op])
        return state(cap, full, delimiter, ready)

    rng = random.Random(211)
    for cap in (0, 1, 3, 8, 16):
        for delimiter in (0, 10, 44, 255):
            # Initialization clears a deliberately nonzero backing.
            assert observe(cap, bytes([99])*cap, False, delimiter, 258) == state(cap, b"", delimiter, False)
            bank = bytes(x for x in range(256) if x != delimiter)
            for n in range(cap + 2):
                full = bank[:n]
                for byte in range(257):
                    got = observe(cap, full[:cap], len(full) > cap, delimiter, byte)
                    want = expected(cap, full, delimiter, byte)
                    assert got == want, (cap, full, delimiter, byte, got, want)

            # Follow natively returned states across complete and partial frames.
            sep = bytes([delimiter])
            streams = [b"", sep, sep+sep, bank[:cap]+sep,
                       bank[:cap+1]+sep+b"x"+sep, bank[:cap+1],
                       bank[:cap+1]+sep+sep+b"42"]
            streams += [bytes(rng.choice((delimiter, 0, 10, 44, 127, 255)) for _ in range(100)) for _ in range(3)]
            for stream in streams:
                prefix, overlong, full = b"", False, b""
                emitted = []
                for op in (*stream, 256):
                    got = observe(cap, prefix, overlong, delimiter, op)
                    want = expected(cap, full, delimiter, op)
                    assert got == want, (cap, delimiter, stream, op, got, want)
                    prefix = bytes(got[:got[cap]])
                    overlong = bool(got[cap+1])
                    if op not in (delimiter, 256):
                        full += bytes([op])
                    if got[cap+2]:
                        emitted.append((prefix, overlong))
                        after = observe(cap, prefix, overlong, delimiter, 257)
                        assert after == state(cap, b"", delimiter, False)
                        prefix, overlong, full = bytes(after[:after[cap]]), bool(after[cap+1]), b""
                pieces = stream.split(sep)
                if pieces[-1] == b"":
                    pieces.pop()
                assert emitted == [(x[:cap], len(x) > cap) for x in pieces], (cap, delimiter, stream, emitted)
    print(f"PASS five capacities, four delimiter choices, {steps} native transitions, {fields} field observations")


if __name__ == "__main__":
    check(sys.argv[1])
