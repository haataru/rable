"""Compare verified native map operations with an independent Python list/dict."""
import ctypes
from itertools import product
import random
import sys


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def observed_stages(cap, a, b, c, va, vb, vc):
    # The dictionary provides associative semantics; the ordered list and
    # initialized physical arrays additionally track stable insertion/removal.
    active = {}
    keys = [99] * cap
    vals = [-77] * cap

    def snapshot(key):
        return (len(active), active.get(key, 32768)+32768,
                *keys, *(x+32768 for x in vals))

    def put(key, value):
        inserted = key not in active and len(active) < cap
        accepted = key in active or inserted
        if accepted:
            idx = len(active) if inserted else list(active).index(key)
            active[key] = value
            keys[idx], vals[idx] = key, value
        return (int(accepted), int(inserted), *snapshot(key))

    def remove(key):
        found = key in active
        pos = list(active).index(key) if found else len(active)
        previous = active.pop(key) if found else -99
        if found:
            # Shift only the active suffix; the now-inactive last cell remains.
            keys[pos:len(active)] = keys[pos+1:len(active)+1]
            vals[pos:len(active)] = vals[pos+1:len(active)+1]
        return (int(found), pos, previous+32768, *snapshot(key))

    return (put(a, va), put(b, vb), put(c, vc), put(a, 42), remove(b), remove(b))


def check(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64] * 8
    entry.restype = NativeResult
    cases = 0
    fields = 0
    rng = random.Random(199)
    samples = [(a,b,c,*v) for (a,b,c) in product((0,1,99,2**63,2**64-1), repeat=3)
               for v in ((-32768,32767,0),(7,-77,-99))]
    samples += [(rng.getrandbits(64), rng.getrandbits(64), rng.getrandbits(64),
                 *(rng.randrange(-32768,32768) for _ in range(3))) for _ in range(50)]
    for cap in (0, 1, 2, 3, 8):
        for args in samples:
            for stage, record in enumerate(observed_stages(cap, *args)):
                for field, expected in enumerate(record):
                    v = entry(cap, *args, 64*stage+field)
                    assert (v.status, v.value) == (0, expected), (cap,args,stage,field,v.status,v.value,expected)
                    fields += 1
            cases += 1
    print(f"PASS five capacities, {cases} native map histories, {fields} exact field observations")


if __name__ == "__main__":
    check(sys.argv[1])
