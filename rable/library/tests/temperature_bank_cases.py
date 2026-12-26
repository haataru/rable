"""Independent sensor history oracle vs native Rable scalar ABI.

The Python model keeps whole per-sensor histories. It doesn't simulate the
implementation's map update or saturated integer transition.
"""
import ctypes
import random
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def side(reading):
    return -1 if reading < 20 else 1 if reading > 80 else 0


def streak(history):
    if not history:
        return 0
    last = side(history[-1])
    if len(history) > 1 and side(history[-2]) == last:
        return 2 * last
    return last


def reference(cap, a, b, c, x, y):
    histories = {}  # Python dictionaries preserve registration order.
    result = []
    actions = [("add", a, 0), ("add", b, 0), ("read", a, x),
               ("add", a, 0), ("read", b, y), ("add", c, 0),
               ("read", a, y), ("read", b, x), ("read", c, 81)]
    for op, key, value in actions:
        if op == "add":
            if key in histories:
                code = 1
            elif len(histories) == cap:
                code = 2
            else:
                histories[key] = []
                code = 0
        elif key not in histories:
            code = 0
        else:
            history = histories[key]
            before = streak(history)
            history.append(value)
            after = streak(history)
            code = 1 + 2 * (abs(after) == 2 and after != before)
            code += 4 * (abs(before) == 2 and after != before)
        # Inspect the complete initialized backing storage as well as active
        # sensor histories. New entries append; existing keys never move.
        keys = list(histories) + [99] * (cap - len(histories))
        values = [streak(h) for h in histories.values()] + [127] * (cap - len(histories))
        result.append([code, len(histories), *keys, *(x + 128 for x in values)])
    return result


def main(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 7
    entry.restype = NativeResult
    rng = random.Random(71119)
    fields = histories = 0
    ids = [0, 1, 2, 99, 2**64 - 1]
    temperatures = [-32768, 0, 19, 20, 50, 80, 81, 32767]
    for cap in [0, 1, 2, 3, 8]:
        cases = [(0, 1, 2, 81, 32767), (0, 1, 2, 19, -32768),
                 (2**64 - 1, 0, 2, 80, 81), (99, 99, 99, 81, 81),
                 (0, 1, 0, 19, 81), (99, 2, 0, 32767, 20)]
        cases += [(*[rng.choice(ids) for _ in range(3)],
                   rng.choice(temperatures), rng.choice(temperatures))
                  for _ in range(100)]
        for a,b,c,x,y in cases:
            for stage, expected in enumerate(reference(cap,a,b,c,x,y)):
                for field, value in enumerate(expected):
                    got = entry(cap,a,b,c,x,y,stage*32+field)
                    assert (got.status, got.value) == (0,value), (
                        cap,a,b,c,x,y,stage,field,value,got.status,got.value)
                    fields += 1
            histories += 1
    print(f"PASS: {histories} native multi-sensor histories; {fields} exact fields")


if __name__ == "__main__":
    main(sys.argv[1])
