"""Independent compact-status mapping oracle and supplied line interpretation."""
import ctypes
import json
from pathlib import Path
import random
import subprocess
import sys

sys.dont_write_bytecode = True
from bounded_line_stdio_cases import ROOT, corpus, oracle, self_test

MAPPING = {
    0: 0, 1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6,
    40001: 64, 40002: 65, 40003: 66, 40004: 67,
    50001: 80, 50002: 81,
}
KIND_CODE = {"lf": 0, "partial_eof": 1, "empty_eof": 2, "overlong": 3, "read_error": 4}


class NativeResult(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint64), ("value", ctypes.c_uint64)]


def check_native(path):
    entry = ctypes.CDLL(path).rable_entry_scalar
    entry.argtypes = [ctypes.c_uint64]
    entry.restype = NativeResult
    rng = random.Random(261227)
    cases = set(MAPPING)
    cases.update(range(256))
    for valid in MAPPING:
        for delta in (-1, 1):
            if valid + delta >= 0:
                cases.add(valid + delta)
    cases.add(2**64-1)
    cases.update(rng.getrandbits(64) for _ in range(512))
    for code in sorted(cases):
        report = entry(code)
        expected = MAPPING.get(code, 255)
        assert (report.status, report.value) == (0, expected), (code, report.status, report.value, expected)
    print(f"PASS {len(cases)} exact native mapping cases, all 13 known and unsupported encodings")


def check_reference(path):
    cli = Path(path).resolve(strict=True)
    source = ROOT / "rable/library/temperature_line_compact_stdio.rb"
    cases = corpus()
    self_test(cases)
    args = [str(cli), "interpret-line-stdio", str(source),
            *(case.data.hex() + ":" + case.terminal for case in cases)]
    run = subprocess.run(args, check=True, capture_output=True, timeout=180)
    report = json.loads(run.stdout)
    assert report["profile"] == "bounded-line-stdio-reference-only"
    assert report["proof_verified"] is True
    assert report["admitted"] is report["execution_supported"] is report["transport_verified"] is False
    observations = report["observations"]
    assert len(observations) == len(cases)
    seen = set()
    for case, got in zip(cases, observations, strict=True):
        expected = oracle(case)
        code = expected.status
        if code is None:
            code = 50001 if expected.kind == "empty_eof" else 50002
        want = {
            "kind": KIND_CODE[expected.kind],
            "lo": expected.lo, "hi": expected.hi, "used": expected.used,
            "attempts": expected.attempts, "consumed": expected.consumed,
            "unused_replies": len(case.data) + 1 - expected.attempts,
            "result": MAPPING[code],
        }
        assert got == want, (case, got, want)
        seen.add(got["result"])
    assert seen == set(MAPPING.values()), seen
    print(f"PASS {len(cases)} compact source-reference observations, all status categories; no line ELF executed")


if __name__ == "__main__":
    if len(sys.argv) != 3 or not __debug__:
        raise SystemExit("usage: temperature_line_compact_cases.py native|reference PATH")
    mode, path = sys.argv[1:]
    if mode == "native":
        check_native(path)
    elif mode == "reference":
        check_reference(path)
    else:
        raise SystemExit("unknown check mode")
