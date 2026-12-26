"""Native observations vs a retrospective oracle over the complete sample history."""
import ctypes
import itertools
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def side(value, low, high):
    if value < low:
        return -1
    if value > high:
        return 1
    return 0


def retrospective(history, low, high):
    """Classify the last two measurements; never use the native tracker state."""
    if not history:
        return 0
    latest = side(history[-1], low, high)
    if len(history) > 1 and latest == side(history[-2], low, high):
        return 2 * latest
    return latest


def encoded(prior, now):
    return now + 2 + 8 * (abs(now) == 2 and prior != now) + 16 * (abs(prior) == 2 and prior != now)


def main(path):
    native = ctypes.CDLL(path).rable_entry_scalar
    native.argtypes = [ctypes.c_uint64] * 4
    native.restype = NativeResult
    calls = 0

    def check(history, low, high, previous):
        nonlocal calls
        expected = retrospective(history, low, high)
        prior = retrospective(history[:-1], low, high)
        assert previous == prior
        result = native(low, high, previous, history[-1])
        assert result.status == 0, (history, result.status)
        actual = result.value
        assert actual == encoded(prior, expected), (history, low, high, previous, actual)
        calls += 1
        return (actual % 8) - 2

    # Every signed reading, including the endpoints of the band, after every
    # reachable phase. Supply representative *histories* to the independent oracle.
    low, high = 20, 80
    for prefix in [[], [19], [19, 19], [81], [81, 81]]:
        previous = retrospective(prefix, low, high)
        for reading in range(-32768, 32768):
            check(prefix + [reading], low, high, previous)

    # Reuse actual returned state across each prefix. Include degenerate bands,
    # extremes, transitions directly from one side to the other, and repeated
    # runs; the oracle recomputes from chronological raw measurements.
    for low, high in [(20, 80), (-10, 10), (0, 0), (-32768, -32768),
                      (32767, 32767), (-32768, 32767)]:
        alphabet = sorted({max(-32768, low - 1), low, high, min(high + 1, 32767)})
        for trace in itertools.product(alphabet, repeat=5):
            previous = 0
            for i in range(len(trace)):
                previous = check(trace[:i + 1], low, high, previous)
    print(f"PASS: {calls} exact native temperature transitions; all i16 readings across five states")


if __name__ == "__main__":
    main(sys.argv[1])
