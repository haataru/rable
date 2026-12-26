#!/usr/bin/env python3
"""Check the real proof-only line-output projection against the independent oracle."""
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
from temperature_line_presentation_cases import corpus, oracle, self_test, MAPPING, KINDS

if len(sys.argv) != 2 or not __debug__:
    raise SystemExit("usage: python3 check-line-output-reference.py RABLE_CLI")
cli = Path(sys.argv[1]).resolve(strict=True)
source = Path(__file__).resolve().parents[2] / "library/temperature_line_output_example.rb"
cases = corpus()
self_test(cases)
args = [str(cli), "interpret-line-output", str(source),
        *(case.data.hex() + ":" + case.terminal for case in cases)]
run = subprocess.run(args, check=True, capture_output=True, timeout=300)
report = json.loads(run.stdout)
assert report["profile"] == "bounded-line-output-reference-only"
assert report["proof_verified"] is True
assert report["admitted"] is report["execution_supported"] is report["transport_verified"] is False
observations = report["observations"]
assert len(observations) == len(cases)
seen = set()
for case, got in zip(cases, observations, strict=True):
    event = oracle(case)
    code = event.status
    if code is None:
        code = 50001 if event.kind == "empty_eof" else 50002
    status, text = MAPPING[code]
    padded = text.ljust(16, b"\0")
    expected = {
        "kind": KINDS[event.kind], "lo": event.lo, "hi": event.hi,
        "used": event.used, "attempts": event.attempts, "consumed": event.consumed,
        "unused_replies": len(case.data) + 1 - event.attempts,
        "output_lo": int.from_bytes(padded[:8], "little"),
        "output_hi": int.from_bytes(padded[8:], "little"),
        "output_used": len(text), "status": status, "output_hex": text.hex(),
    }
    assert got == expected, (case, got, expected)
    seen.add(status)
assert seen == {status for status,_ in MAPPING.values()}
print(f"PASS {len(cases)} exact interpreted line output observations, all status categories; no host writes or ELF execution")
