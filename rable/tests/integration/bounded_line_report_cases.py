#!/usr/bin/env python3
"""Pure independent read/report/write oracle; never invokes a compiler or ELF.

Default: validate deterministic fixtures. --jsonl: emit compact model rows,
with expected results computed only from the independent framing/classification
oracle, literal report mapping, and abstract one-byte write replies.
"""
from dataclasses import dataclass
import json
import sys

sys.dont_write_bytecode = True
from bounded_line_stdio_cases import InputCase, corpus, oracle, self_test as check_read_oracle
from temperature_line_presentation_cases import KINDS, MAPPING

CAPACITY = 16
TRANSPORT_FAILURE = 255
SUCCESS, ZERO, ERROR = "success", "zero", "error"

if not __debug__:
    raise RuntimeError("run this acceptance oracle without Python -O")


@dataclass(frozen=True)
class PackedReport:
    backing: bytes
    used: int
    source_status: int

    def __post_init__(self):
        if len(self.backing) != CAPACITY or not 0 <= self.used <= CAPACITY:
            raise ValueError("report must have a 16-byte backing and bounded active extent")
        # The composed transport protocol requires a separate failure value.
        # A generic source status 255 does not meet that protocol premise.
        if not 0 <= self.source_status < TRANSPORT_FAILURE:
            raise ValueError("source status must be distinct from transport failure")

    @property
    def active(self):
        return self.backing[:self.used]

    @property
    def lo(self):
        return int.from_bytes(self.backing[:8], "little")

    @property
    def hi(self):
        return int.from_bytes(self.backing[8:], "little")


@dataclass(frozen=True)
class WriteResult:
    completion: str
    attempted: bytes
    attempted_replies: tuple[str, ...]
    accepted: bytes
    unused: tuple[str, ...]
    # None is inconclusive, never an expected successful process exit.
    expected_exit: int | None


def expected_report(case: InputCase):
    frame = oracle(case)
    code = frame.status
    if code is None:
        code = {"empty_eof": 50001, "read_error": 50002}[frame.kind]
    compact, text = MAPPING[code]
    report = PackedReport(text.ljust(CAPACITY, b"\x00"), len(text), compact)
    return frame, code, report


def observe_report(report, replies):
    """One-byte specialization of abstract writes, not a host write model.

    A completed success accepts one byte; zero/error terminate without
    accepting the attempted byte. A missing reply is inconclusive, an unused
    suffix is not supplied to any attempted operation. Find the first stop
    in the bounded window rather than implementing a runtime write loop.
    """
    replies = tuple(replies)
    if any(reply not in (SUCCESS, ZERO, ERROR) for reply in replies):
        raise ValueError("invalid abstract write reply")
    active = report.active
    window = replies[:len(active)]
    stop = next((i for i, reply in enumerate(window) if reply != SUCCESS), None)
    if stop is not None:
        completion = "zero_progress" if window[stop] == ZERO else "write_error"
        return WriteResult(completion, active[:stop+1], window[:stop+1],
                           active[:stop], replies[stop+1:], TRANSPORT_FAILURE)
    written = len(window)
    completion = "complete" if written == len(active) else "incomplete"
    return WriteResult(completion, active[:written], window, active[:written],
                       replies[written:], report.source_status if completion == "complete" else None)


def observe(case, replies):
    """Return framing, full mathematical code, literal report, and write trace."""
    frame, code, report = expected_report(case)
    return frame, code, report, observe_report(report, replies)


def class_representatives(cases):
    representatives = {}
    for case in cases:
        _, code, _ = expected_report(case)
        representatives.setdefault(code, case)
    assert set(representatives) == set(MAPPING)
    return tuple(representatives[code] for code in sorted(representatives))


def success_cases(cases):
    for case in cases:
        _, _, report = expected_report(case)
        # The extra responses must remain untouched after complete delivery.
        yield case, (SUCCESS,) * report.used + (ZERO, ERROR)


def interrupted_cases(report):
    for offset in range(report.used):
        prefix = (SUCCESS,) * offset
        yield prefix  # schedule exhausted, not a synthetic write error
        for failed in (ZERO, ERROR):
            yield prefix + (failed, SUCCESS, ERROR)  # real unused suffix


def report_cases(cases=None):
    """Full existing read corpus once; interruptions only on class representatives."""
    cases = corpus() if cases is None else tuple(cases)
    yield from success_cases(cases)
    for case in class_representatives(cases):
        _, _, report = expected_report(case)
        for replies in interrupted_cases(report):
            yield case, replies


def generic_cases():
    """Pure active-extent examples, not claims about the analyzer's output set."""
    reports = (
        PackedReport(b"\xff" * CAPACITY, 0, 254),
        PackedReport(b"Z" + b"\xa5" * 15, 1, 42),
        PackedReport(b"0123456789abcde\n", CAPACITY, 81),
    )
    for report in reports:
        yield report, (SUCCESS,) * report.used + (ZERO, ERROR)
        for replies in interrupted_cases(report):
            yield report, replies


def write_row(report, replies, result):
    return {
        "report_lo": report.lo, "report_hi": report.hi, "report_used": report.used,
        "report_hex": report.active.hex(), "source_status": report.source_status,
        "write_replies": replies, "write_completion": result.completion,
        "attempted_hex": result.attempted.hex(), "accepted_hex": result.accepted.hex(),
        "attempted_replies": result.attempted_replies,
        "write_attempts": len(result.attempted), "unused_write_replies": result.unused,
        "expected_exit": result.expected_exit,
    }


def rows(cases=None):
    for case, replies in report_cases(cases):
        frame, code, report, result = observe(case, replies)
        yield {
            "schema_version": 1, "fixture": "measurement", "input_hex": case.data.hex(), "terminal": case.terminal,
            "kind": KINDS[frame.kind], "lo": frame.lo, "hi": frame.hi, "used": frame.used,
            "read_attempts": frame.attempts, "read_consumed": frame.consumed,
            "unused_read_replies": len(case.data) + 1 - frame.attempts,
            "mathematical_code": code, **write_row(report, replies, result),
        }
    for report, replies in generic_cases():
        yield {"schema_version": 1, "fixture": "generic_report", **write_row(report, replies, observe_report(report, replies))}


def check_write(report, replies):
    got = observe_report(report, replies)
    # Independent step-by-step reconstruction of attempted and accepted bytes,
    # contrasting the oracle's finite first-stop search above.
    attempted = bytearray()
    accepted = bytearray()
    used = []
    completion = "complete" if report.used == 0 else "incomplete"
    for byte, reply in zip(report.active, replies):
        attempted.append(byte)
        used.append(reply)
        if reply != SUCCESS:
            completion = {ZERO: "zero_progress", ERROR: "write_error"}[reply]
            break
        accepted.append(byte)
        if len(accepted) == report.used:
            completion = "complete"
            break
    exit_status = (None if completion == "incomplete" else report.source_status
                   if completion == "complete" else TRANSPORT_FAILURE)
    assert got == WriteResult(completion, bytes(attempted), tuple(used), bytes(accepted),
                              replies[len(used):], exit_status), (report, replies, got)
    assert len(got.attempted) <= report.used <= CAPACITY
    assert got.accepted == report.active[:len(got.accepted)]
    assert got.attempted == report.active[:len(got.attempted)]
    if completion == "complete":
        assert got.accepted == report.active and got.expected_exit == report.source_status
    if completion in ("zero_progress", "write_error"):
        assert len(got.attempted) == len(got.accepted) + 1
        assert got.expected_exit == TRANSPORT_FAILURE != report.source_status
        assert len(got.unused) == 2
    if completion == "incomplete":
        assert got.expected_exit is None and not got.unused
    return got


def self_test(cases):
    check_read_oracle(cases)
    known = set()
    kinds = set()
    failures = set()
    incompletes = set()
    count = 0
    for case, replies in report_cases(cases):
        frame, code, report = expected_report(case)
        known.add(code)
        kinds.add(frame.kind)
        assert 0 < report.used <= CAPACITY
        assert report.active[-1:] == b"\n" and b"\n" not in report.active[:-1]
        got = check_write(report, replies)
        if got.completion in ("zero_progress", "write_error"):
            failures.add((code, len(got.accepted), got.completion))
            assert b"\n" not in got.accepted
        if got.completion == "incomplete":
            incompletes.add((code, len(got.accepted)))
        count += 1
    assert known == set(MAPPING) and kinds == set(KINDS)
    assert failures == {(code, offset, failure) for code, (_, text) in MAPPING.items()
                        for offset in range(len(text)) for failure in ("zero_progress", "write_error")}
    assert incompletes == {(code, offset) for code, (_, text) in MAPPING.items()
                           for offset in range(len(text))}
    generic_count = 0
    for report, replies in generic_cases():
        got = check_write(report, replies)
        assert got.attempted == report.active[:len(got.attempted)]
        generic_count += 1
    for backing, used, status in [(b"x" * CAPACITY, 17, 0), (b"x" * CAPACITY, 1, 255),
                                  (b"x" * CAPACITY, 1, 256)]:
        try:
            PackedReport(backing, used, status)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid composed report was accepted")
    return count, len(failures), len(incompletes), generic_count


if __name__ == "__main__":
    cases = corpus()
    counts = self_test(cases)
    if sys.argv[1:] == ["--jsonl"]:
        for row in rows(cases):
            print(json.dumps(row, separators=(",", ":"), sort_keys=True))
    elif not sys.argv[1:]:
        count, failures, incompletes, generic_count = counts
        print(f"PASS {count} measurement report cases: {len(cases)} complete reads/writes, "
              f"{failures} failed offsets, {incompletes} incomplete offsets; "
              f"{generic_count} generic active-extent cases; no compiler or ELF executed")
    else:
        raise SystemExit("usage: bounded_line_report_cases.py [--jsonl]")
