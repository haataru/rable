"""Independent whole accepted-history oracle for transactional line tracking."""
import ctypes
import itertools
import re
import sys

sys.dont_write_bytecode = True
from bounded_line_stdio_cases import corpus, oracle, self_test


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def entry(path, arity):
    func = ctypes.CDLL(path).rable_entry_scalar
    func.argtypes = [ctypes.c_uint64] * arity
    func.restype = NativeResult
    return func


def side(value):
    return -1 if value < 20 else 1 if value > 80 else 0


def streak(history):
    if not history:
        return 0
    last = side(history[-1])
    if len(history) > 1 and side(history[-2]) == last:
        return 2 * last
    return last


def expected_fields(history, values, error=0):
    if error:
        return (error, streak(history) + 2, 20, 80, 0, 0, 0, 0)
    # Recompute the streak from the last two measurements in the complete
    # accepted history. The first opening is the first *new sample* forming
    # a two-element run, even when its predecessor belongs to an earlier line.
    all_values = history + values
    first = len(values)
    above = 0
    for i, reading in enumerate(values):
        at = len(history) + i
        before = streak(all_values[:at])
        after = streak(all_values[:at+1])
        if abs(after) == 2 and after != before:
            first, above = i, int(side(reading) > 0)
            break
    return (0, streak(all_values) + 2, 20, 80, len(values),
            int(first < len(values)), first, above)


def parse_bytes(raw, overlong=False):
    if overlong:
        return [], 4
    tokens = re.findall(rb"[^ \t\r\v\f]+", raw)
    values = []
    for token in tokens:
        if not re.fullmatch(rb"[+-]?[0-9]{1,5}", token):
            return [], 1
        value = int(token)
        if not -32768 <= value <= 32767:
            return [], 2
        values.append(value)
    if len(values) > 4:
        return [], 3
    return values, 0


def check_fields(func, args, expected):
    got = []
    for selector, value in enumerate(expected):
        result = func(*args, selector)
        assert (result.status, result.value) == (0, value), (
            args, selector, expected, result.status, result.value)
        got.append(result.value)
    return got


def main(decoded_path, completed_path):
    decoded = entry(decoded_path, 7)
    completed = entry(completed_path, 6)
    decoded_cases = decoded_fields = 0
    # Every active/inactive combination up to four readings in below/in-band/
    # above classes. Vary initial saturated phase and add edge values/padding.
    for history in [[19, 19], [19], [], [81], [81, 81]]:
        for size in range(5):
            for values in itertools.product([19, 20, 81], repeat=size):
                values = list(values)
                supplied = values + [32767, -32768, 80, 19][:4-size]
                expected = expected_fields(history, values)
                check_fields(decoded, (streak(history), *supplied, size), expected)
                decoded_cases += 1
                decoded_fields += len(expected)
        for values in [[-32768, 32767, 80, 20], [32767, 32767, -32768, -32768],
                       [20, 80, 20, 80]]:
            expected = expected_fields(history, values)
            check_fields(decoded, (streak(history), *values, 4), expected)
            decoded_cases += 1
            decoded_fields += len(expected)

    # Real supplied line bytes, not separately predecoded numbers. Carry the
    # actual returned phase into the next call. The Python oracle retains only
    # accepted numerical history; any rejected line contributes zero readings.
    completed_cases = completed_fields = 0

    def trace(frames):
        nonlocal completed_cases, completed_fields
        history = []
        previous = 0
        for raw, overlong in frames:
            values, error = parse_bytes(raw, overlong)
            assert previous == streak(history)
            padded = raw.ljust(16, b"\0")
            args = (previous,
                    int.from_bytes(padded[:8], "little"),
                    int.from_bytes(padded[8:], "little"),
                    len(raw), overlong)
            expected = expected_fields(history, values, error)
            got = check_fields(completed, args, expected)
            previous = got[1] - 2
            if not error:
                history += values
            assert previous == streak(history)
            completed_cases += 1
            completed_fields += len(expected)

    trace([(line, overlong) for line, overlong in [
        (b"81", False), (b"91 x", False), (b"92", False),
        (b"", False), (b"100", False), (b"1 2 3 4 5", False),
        (b" ", False), (b"0", False), (b"0 32768", False),
        (b" " * 16, True), (b"0", False), (b"20", False),
        (b"19", False), (b"19", False), (b"81 81 0 0", False),
    ]])
    cases = corpus()
    self_test(cases)
    frames = []
    for case in cases:
        event = oracle(case)
        if event.kind in ("empty_eof", "read_error"):
            continue  # these are not completed line input
        frames.append((case.data[:event.used], event.kind == "overlong"))
    # Split long corpus into streams to keep the independent history oracle
    # bounded during testing, not as a limit of the library transition.
    for i in range(0, len(frames), 64):
        trace(frames[i:i+64])
    print(f"PASS {decoded_cases} decoded batch cases / {decoded_fields} native fields; "
          f"{completed_cases} chronological completed-line cases / {completed_fields} fields")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
