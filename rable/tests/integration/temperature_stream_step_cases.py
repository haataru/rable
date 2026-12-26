"""Independent acceptance oracle over supplied completed line observations."""
import ctypes
import itertools
import re
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def parse(raw):
    values = []
    tokens = re.findall(rb"[^ \t\r\v\f]+", raw)
    for token in tokens:
        if not re.fullmatch(rb"[+-]?[0-9]{1,5}", token):
            return 64, []
        value = int(token)
        if not -32768 <= value <= 32767:
            return 65, []
        values.append(value)
    return (66, []) if len(values) > 4 else (0, values)


def streak(history):
    def side(n):
        return -1 if n < 20 else 1 if n > 80 else 0
    if not history:
        return 0
    s = side(history[-1])
    return 2 * s if len(history) > 1 and side(history[-2]) == s else s


def expected(history, raw, kind):
    if kind == 2:
        return history, 80, b""
    if kind == 3:
        return history, 67, b"line too long\n"
    if kind == 4:
        return history, 81, b"read error\n"
    error, values = parse(raw)
    if error:
        text = {64: b"malformed\n", 65: b"out of range\n", 66: b"invalid count\n"}[error]
        return [], error, text  # break physical continuity on rejected line
    complete = history + values
    for i, reading in enumerate(values):
        at = len(history) + i
        old, new = streak(complete[:at]), streak(complete[:at + 1])
        if abs(new) == 2 and new != old:
            above = reading > 80
            code = 2 * i + (2 if above else 1)
            text = f"open {'above' if above else 'below'} {i}\n".encode("ascii")
            return complete, code, text
    return complete, 0, b"no new alarm\n"


def observe(fn, actual, history, raw, kind):
    # Input suffix is intentionally nonzero: only the supplied extent counts.
    data = raw.ljust(16, b"\x9e")
    lo, hi = int.from_bytes(data[:8], "little"), int.from_bytes(data[8:], "little")
    args = (actual & ((1 << 64) - 1), lo, hi, len(raw), kind)
    future, code, report = expected(history, raw, kind)
    padded = report.ljust(16, b"\0")
    fields = (code, streak(future) + 2, 20, 80, int(kind != 0), len(report),
              int.from_bytes(padded[:8], "little"), int.from_bytes(padded[8:], "little"))
    observed = []
    for i, want in enumerate(fields):
        got = fn(*args, i)
        assert (got.status, got.value) == (0, want), (args, i, fields, got.status, got.value)
        observed.append(got.value)
    return observed[1] - 2, future, code


def main(path):
    fn = ctypes.CDLL(path).rable_entry_scalar
    fn.argtypes = [ctypes.c_uint64] * 6
    fn.restype = NativeResult
    cases = 0
    for history in [[19, 19], [19], [], [81], [81, 81]]:
        for size in range(5):
            for values in itertools.product([19, 20, 81], repeat=size):
                raw = b" ".join(str(v).encode() for v in values)
                for kind in (0, 1) if raw else (0,):
                    observe(fn, streak(history), history, raw, kind)
                    cases += 1
        for raw, kind in [(b"bad", 0), (b"32768", 0), (b"1 2 3 4 5", 0),
                          (b"bad", 1), (b"", 2), (b"91" + b" " * 14, 3), (b"92", 4)]:
            observe(fn, streak(history), history, raw, kind)
            cases += 1
    scripts = [
        [(b"91", 0), (b"92", 0), (b"93", 0), (b"70", 0), (b"", 2)],
        [(b"91", 0), (b"bad", 0), (b"92", 0), (b"93", 1)],
        [(b"19", 0), (b"18", 0), (b"80", 0), (b"70 70 91 92", 1)],
        [(b"91", 0), (b"91" + b" " * 14, 3)],
        [(b"91", 0), (b"92", 4)],
    ]
    expected_codes = [[0, 2, 0, 0, 80], [0, 64, 0, 2], [0, 1, 0, 8], [0, 67], [0, 81]]
    for script, want in zip(scripts, expected_codes):
        state, history, codes = 0, [], []
        for raw, kind in script:
            state, history, code = observe(fn, state, history, raw, kind)
            codes.append(code)
            cases += 1
            if kind != 0:
                break
        assert codes == want, (script, codes, want)
    print(f"PASS: {cases} independent supplied-line steps, {8 * cases} native fields, five stateful histories")


if __name__ == "__main__":
    main(sys.argv[1])
