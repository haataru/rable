"""Run one already-built ELF on the full byte domain with a separate oracle."""

import hashlib
from pathlib import Path
import subprocess
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(path):
    program = Path(path).resolve()
    original = digest(program)
    calls = 0

    def check(data, expected_status, expected_stdout):
        nonlocal calls
        # The executable is the only program invoked for each case. Use the
        # temp directory and an empty PATH so source/compiler lookup is absent.
        result = subprocess.run(
            [str(program)],
            input=data,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=program.parent,
            env={"PATH": "", "LC_ALL": "C"},
            check=False,
            timeout=5,
        )
        actual = (result.returncode, result.stdout, result.stderr)
        expected = (expected_status, expected_stdout, b"")
        if actual != expected:
            raise AssertionError((data.hex(), expected, actual))
        if digest(program) != original:
            raise AssertionError("executable bytes changed between invocations")
        calls += 1

    # Python bytes.upper is ASCII-only; non-ASCII and NUL remain unchanged.
    # No implementation or expected image is imported from Rable.
    for value in range(256):
        data = bytes([value])
        check(data, 0, data.upper())
    check(b"", 1, b"")

    # The admitted fixture processes one byte, not an entire stream.
    check(b"aZ", 0, b"A")
    check(b"zA", 0, b"Z")
    check(b"\0ab", 0, b"\0")

    print(f"PASS: {calls} exact native stdout/exit observations, one ELF sha256={original}")


if __name__ == "__main__":
    main(sys.argv[1])
