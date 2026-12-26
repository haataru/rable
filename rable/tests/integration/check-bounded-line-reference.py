#!/usr/bin/env python3
"""Compare the checked source continuation with the independent line oracle.

This runs the existing Rable interpreter with supplied completed reply cases.
It does not build, run, or validate any generated native executable.
"""
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from bounded_line_stdio_cases import ROOT, corpus, oracle, self_test

KIND_CODE = {"lf": 0, "partial_eof": 1, "empty_eof": 2, "overlong": 3, "read_error": 4}


def main():
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("usage: python3 check-bounded-line-reference.py RABLE_CLI")
    cli = Path(sys.argv[1]).resolve(strict=True)
    source = ROOT / "rable/library/temperature_line_stdio_example.rb"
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
    for case, got in zip(cases, observations, strict=True):
        expected = oracle(case)
        result = expected.status
        if result is None:
            result = 50001 if expected.kind == "empty_eof" else 50002
        want = {
            "kind": KIND_CODE[expected.kind],
            "lo": expected.lo, "hi": expected.hi, "used": expected.used,
            "attempts": expected.attempts, "consumed": expected.consumed,
            "unused_replies": len(case.data) + 1 - expected.attempts,
            "result": result,
        }
        assert got == want, (case, got, want)
    print(f"PASS {len(cases)} checked source reference observations match independent oracle; no ELF executed")


if __name__ == "__main__":
    main()
