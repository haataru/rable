#!/usr/bin/env python3
"""Independent acceptance oracle for one bounded LF-framed measurement record.

Without a native executable this checks only the oracle and emits no ELF
claim. Future source/native integration can call check_elf with its agreed
stdout/exit encoding; no final wire encoding is presumed here.
"""
from dataclasses import dataclass
import hashlib
import itertools
from pathlib import Path
import random
import subprocess
import tempfile
from typing import Callable, Iterable

from temperature_line_app import expected as expected_measurements

CAPACITY = 16
ROOT = Path(__file__).resolve().parents[3]
ERROR_CODES = {
    "malformed": 40001,
    "out_of_range": 40002,
    "invalid_count": 40003,
    "line_too_long": 40004,
}

if not __debug__:
    raise RuntimeError("run this acceptance harness without Python -O")


@dataclass(frozen=True)
class InputCase:
    data: bytes
    # The next read after all supplied successful bytes would have this result.
    terminal: str = "eof"


@dataclass(frozen=True)
class Framing:
    kind: str
    lo: int
    hi: int
    used: int
    attempts: int
    consumed: int
    # None denotes no completed measurement record, not a clear record.
    status: int | None

    @property
    def transport_used(self):
        """Existing pure line_status sentinel is 17 only for overlength."""
        return CAPACITY + 1 if self.kind == "overlong" else self.used


def status_code(prefix, overlong=False):
    if overlong:
        return ERROR_CODES["line_too_long"]
    classified = expected_measurements(prefix)
    if "error" in classified:
        return ERROR_CODES[classified["error"]]
    if classified["status"] == "clear":
        return 0
    return 2 * classified["first_index"] + (2 if classified["direction"] == "above" else 1)


def oracle(case):
    if case.terminal not in ("eof", "error"):
        raise ValueError(f"unknown read outcome: {case.terminal}")
    # Finding the first delimiter in just the finite read window is
    # independent of the source accumulator/control-flow implementation.
    window = case.data[:CAPACITY + 1]
    delimiter = window.find(b"\n")
    if delimiter != -1:
        kind, prefix = "lf", window[:delimiter]
        attempts = consumed = delimiter + 1
    elif len(window) > CAPACITY:
        kind, prefix = "overlong", window[:CAPACITY]
        attempts = consumed = CAPACITY + 1
    else:
        prefix = window
        consumed, attempts = len(prefix), len(prefix) + 1
        kind = "read_error" if case.terminal == "error" else (
            "partial_eof" if prefix else "empty_eof")
    padded = prefix.ljust(CAPACITY, b"\x00")
    status = (None if kind in ("empty_eof", "read_error") else
              status_code(prefix, kind == "overlong"))
    return Framing(kind, int.from_bytes(padded[:8], "little"),
                   int.from_bytes(padded[8:], "little"), len(prefix),
                   attempts, consumed, status)


def corpus():
    # Focus on framing rather than duplicate the existing exhaustive line
    # decoder tests. Every extra suffix is intentionally unread by one record.
    rows = [b"", b"\n", b"\n\n", b"91 92", b"91 92\nnext", b"-22 91 92 70",
            b"20 80", b"0 1 2 3 4", b"12x", b"32768", b"-32769", b"-32768",
            b"0 1 2 3 4 x", b"0 1 2 3 4 -32769", b" \t\r\v\f", b"1\x002",
            b"1\xff", b" " * 16, b" " * 17, b"12345678ABCDEFGH",
            b"9" * 1024, b"0 1 2 3 4 5 6 7"]
    cases = [InputCase(row + suffix) for row in rows for suffix in
             (b"", b"\n", b"\n91 92\nignored")]
    # All possible stored prefix lengths: exact EOF, attempted read error
    # (including empty), delimiter, and delimiter followed by further data.
    prefix = b"-22 91\t92 70    "
    for used in range(CAPACITY + 1):
        for terminal in ("eof", "error"):
            cases.append(InputCase(prefix[:used], terminal))
        cases.append(InputCase(prefix[:used] + b"\nfollow-on"))
    # Every possible 17th byte after a known 16-byte valid measurement prefix.
    # LF at offset 16 is not overflow; every other octet is, immediately.
    assert len(prefix) == CAPACITY
    for byte in range(256):
        cases.append(InputCase(prefix + bytes([byte]) + b"\n91 92\n"))
    # Generative ordinary measurement payloads around the calibration and count.
    alphabet = (b"-22", b"20", b"80", b"91")
    for n in range(6):
        for values in itertools.product(alphabet, repeat=n):
            row = b" ".join(values)
            cases.append(InputCase(row + b"\nextra"))
    # Seeded ordinary text, whitespace, delimiters and anomalous bytes.
    rng = random.Random(20261226)
    alphabet = b" -+0123456789\t\r\v\f\n\x00\xff"
    for n in range(65):
        data = bytes(rng.choice(alphabet) for _ in range(n))
        cases.append(InputCase(data))
        cases.append(InputCase(data, "error"))
    return tuple(dict.fromkeys(cases))


def self_test(cases):
    # Literal expected values establish independent framing and error priorities.
    examples = {
        InputCase(b""): Framing("empty_eof", 0, 0, 0, 1, 0, None),
        InputCase(b"\ntrail"): Framing("lf", 0, 0, 0, 1, 1, 0),
        InputCase(b"", "error"): Framing("read_error", 0, 0, 0, 1, 0, None),
        InputCase(b"91 92"): Framing("partial_eof", 0x3239203139, 0, 5, 6, 5, 2),
        InputCase(b"91 92", "error"): Framing("read_error", 0x3239203139, 0, 5, 6, 5, None),
        InputCase(b"12345678ABCDEFGH\nTAIL"): Framing(
            "lf", 0x3837363534333231, 0x4847464544434241, 16, 17, 17, 40001),
        InputCase(b"12345678ABCDEFGHX\nTAIL"): Framing(
            "overlong", 0x3837363534333231, 0x4847464544434241, 16, 17, 17, 40004),
    }
    for case, want in examples.items():
        assert oracle(case) == want, (case, oracle(case), want)
    for data, want in [(b"-22 -1", 1), (b"91 92", 2), (b"20 -1 -2", 3),
                       (b"80 91 92", 4), (b"20 80 -1 -2", 5), (b"20 80 91 92", 6),
                       (b"20 80", 0), (b"12x", 40001), (b"32768", 40002),
                       (b"1 2 3 4 5", 40003), (b"1 2 3 4 5 x", 40001),
                       (b"1 2 3 4 5 32768", 40002)]:
        assert oracle(InputCase(data)).status == want, (data, want)
    # Independently walk a finite sequence of read responses and reconstruct
    # exact framing and little-endian words by shifts, rather than split/find.
    for case in cases:
        got = oracle(case)
        prefix = []
        consumed = attempts = lo = hi = 0
        for byte in itertools.chain(case.data, [None]):
            attempts += 1
            if byte is None:
                kind = "read_error" if case.terminal == "error" else (
                    "partial_eof" if prefix else "empty_eof")
                break
            consumed += 1
            if byte == 10:
                kind = "lf"
                break
            if len(prefix) == CAPACITY:
                kind = "overlong"
                break
            i = len(prefix)
            prefix.append(byte)
            if i < 8:
                lo |= byte << (8 * i)
            else:
                hi |= byte << (8 * (i - 8))
        assert (got.kind, got.lo, got.hi, got.used, got.attempts, got.consumed) == (
            kind, lo, hi, len(prefix), attempts, consumed), (case, got)
        assert got.attempts <= 17 and got.consumed <= got.attempts
        assert got.transport_used == (17 if kind == "overlong" else len(prefix))
        assert (got.status is None) == (kind in ("empty_eof", "read_error"))


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_elf(path: Path, expectation: Callable[[Framing], tuple[int, bytes]],
              cases: Iterable[InputCase]):
    """Compare a supplied, previously built test ELF against an agreed encoding.

    This is not a compiler or application implementation. Use a seekable
    private stdin fixture so the inherited file offset independently exposes
    exact consumption (including delimiter or overflow byte), not a claim
    printed by the executable. A native initial read error uses a write-only
    stdin descriptor. Error after a nonempty prefix remains model-only unless
    an equivalent controlled host response becomes available. A native file
    offset does not count unsuccessful read attempts; those stay model checks.
    """
    program = path.resolve(strict=True)
    with program.open("rb") as stream:
        header = stream.read(20)
    if (len(header) != 20 or header[:6] != b"\x7fELF\x02\x01" or
            header[16:20] != b"\x02\x00\x3e\x00"):
        raise ValueError("expected a supplied Linux x86-64 ET_EXEC fixture")
    original = file_digest(program)
    observed = modeled_only = 0
    with tempfile.TemporaryDirectory(prefix="rable-one-line-check-") as temp:
        directory = Path(temp).resolve()
        if directory.is_relative_to(ROOT):
            raise ValueError("temporary directory must be outside the source checkout")
        input_path = directory / "stdin"
        for case in cases:
            framing = oracle(case)
            if framing.kind == "read_error" and framing.used:
                modeled_only += 1
                continue
            expected_exit, expected_stdout = expectation(framing)
            if file_digest(program) != original:
                raise AssertionError("ELF changed before invocation")
            input_path.write_bytes(case.data)
            mode = "wb" if framing.kind == "read_error" else "rb"
            with input_path.open(mode, buffering=0) as stdin:
                result = subprocess.run([str(program)], stdin=stdin,
                                        capture_output=True, timeout=5,
                                        cwd=directory, env={"PATH": "", "LC_ALL": "C"})
                consumed = stdin.tell()
            assert (result.returncode, result.stdout, result.stderr, consumed) == (
                expected_exit, expected_stdout, b"", framing.consumed), (case, framing, result, consumed)
            assert file_digest(program) == original, "ELF changed after invocation"
            observed += 1
    return {"elf_sha256": original, "native_cases": observed, "modeled_only": modeled_only}


if __name__ == "__main__":
    cases = corpus()
    self_test(cases)
    print(f"PASS independent one-line oracle: {len(cases)} deterministic cases; no ELF executed")
