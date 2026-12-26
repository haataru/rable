#!/usr/bin/env python3
"""Compare actual checked source stream transitions to an independent oracle."""
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from temperature_multiline_reference_cases import cases, oracle, self_test, write_token


def compare(actual, expected, path):
    # bool and int compare equal in Python; require the declared JSON type.
    assert type(actual) is type(expected), (path, type(actual), type(expected))
    if isinstance(expected, dict):
        assert actual.keys() == expected.keys(), (path, actual.keys(), expected.keys())
        for key in expected:
            compare(actual[key], expected[key], f"{path}.{key}")
    elif isinstance(expected, list):
        assert len(actual) == len(expected), (path, len(actual), len(expected))
        for i, (got, want) in enumerate(zip(actual, expected, strict=True)):
            compare(got, want, f"{path}[{i}]")
    else:
        assert actual == expected, (path, actual, expected)


def arguments(case):
    terminal = "none" if case.terminal == "missing" else case.terminal
    reads = case.data.hex() + ":" + terminal
    writes = ",".join(write_token(reply) for reply in case.writes) or "none"
    return reads, writes


def check_group(cli, source, group, returncode):
    args = [str(cli), "interpret-stream-transition", str(source)]
    for case in group:
        args.extend(arguments(case))
    # The CLI runs the ordinary proof admission independently for this group.
    # This wall-clock bound is not an increase to any proof/fuel budget.
    run = subprocess.run(args, capture_output=True, timeout=600)
    assert run.returncode == returncode, (run.returncode, run.stderr.decode(errors="replace"))
    report = json.loads(run.stdout)
    assert report["profile"] == "bounded-stream-transition-reference-only"
    assert report["proof_verified"] is True
    assert report["admitted"] is report["execution_supported"] is report["transport_verified"] is False
    assert len(report["observations"]) == len(group)
    for case, got in zip(group, report["observations"], strict=True):
        compare(got, oracle(case), case.name)
    return report["observations"]


def main():
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("usage: python3 check-temperature-multiline-reference.py RABLE_CLI")
    cli = Path(sys.argv[1]).resolve(strict=True)
    source = Path(__file__).resolve().parents[2] / "library/temperature_stream_profile_example.rb"
    self_test()
    subprocess.run([str(cli), "verify-stream-transition", str(source)], check=True, timeout=300)
    fixtures = cases()
    observed = [c for c in fixtures if oracle(c)["status"] == "observed"]
    inconclusive = [c for c in fixtures if oracle(c)["status"] == "inconclusive"]
    results = check_group(cli, source, observed, 0) + check_group(cli, source, inconclusive, 1)
    # An invalid CLI token is not an abstract completed reply. No JSON means
    # no fabricated observed/inconclusive schedule or partial success record.
    invalid = subprocess.run([str(cli), "interpret-stream-transition", str(source), "nothex:eof", "none"],
                             capture_output=True, timeout=300)
    assert invalid.returncode != 0 and not invalid.stdout, (invalid.returncode, invalid.stdout)
    line_count = sum(len(o["lines"]) for o in results)
    write_count = sum(o["write_attempts"] for o in results)
    print(f"PASS: {len(results)} exact supplied stream schedules ({len(inconclusive)} inconclusive), "
          f"{line_count} started line traces, {write_count} completed write responses. "
          "Actual proved source transitions only; no host I/O or native stream execution.")


if __name__ == "__main__":
    main()
