"""Observe the actual static Rable executables using local scratch files."""
from pathlib import Path
import fcntl
import os
import subprocess
import sys
import tempfile


def observe(command, data, scratch):
    with tempfile.TemporaryFile(mode="w+b", dir=scratch) as incoming:
        incoming.write(data)
        incoming.seek(0)
        result = subprocess.run(
            command, stdin=incoming, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=5, check=False,
        )
        return result.returncode, result.stdout, result.stderr, incoming.tell()


def expect(command, data, expected, cursor, scratch):
    result = observe(command, data, scratch)
    assert result == (expected, b"", b"", cursor), (data.hex(), expected, cursor, result)


def error_input(program, scratch):
    path = scratch / "wrong-direction.bin"
    descriptor = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    try:
        with os.fdopen(descriptor, "wb") as writer:
            assert fcntl.fcntl(writer, fcntl.F_GETFL) & os.O_ACCMODE == os.O_WRONLY
            result = subprocess.run(
                [program], stdin=writer, stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, timeout=5, check=False,
            )
        assert (result.returncode, result.stdout, result.stderr) == (4, b"", b""), result
    finally:
        path.unlink()


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: observe.py MAIN_EXE EMPTY_EXE")
    program, empty = (str(Path(arg).resolve()) for arg in sys.argv[1:])
    count = 0
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        for value in range(256):
            data = bytes([value])
            try:
                data.decode("utf-8", errors="strict")
                expected = 1
            except UnicodeDecodeError:
                expected = 2
            # Deliberately leave following input unread; shared file
            # offset detects an unintended second read.
            expect([program], data + b"unread", expected, 1, scratch)
            count += 1
        expect([program], b"", 3, 0, scratch)
        error_input(program, scratch)
        count += 2
        # The source has a single 1 MiB allocation. Both payload variants
        # succeed with a 1.5 MiB AS limit that cannot fit a second 1 MiB
        # allocation; conversion is not a full-capacity copy or reserve.
        tight = ["prlimit", "--core=0:0", "--as=1572864:1572864", "--", program]
        expect(tight, b"\x00unread", 1, 1, scratch)
        expect(tight, b"\xffunread", 2, 1, scratch)
        count += 2
        # Reserve denial is handled before input; it must not masquerade
        # as empty/valid UTF-8 or consume any part of the readable file.
        denied = ["prlimit", "--core=0:0", "--as=524288:524288", "--", program]
        for data in (b"", b"A", b"\xff"):
            expect(denied, data, 5, 0, scratch)
            count += 1
        expect([empty], b"unread", 7, 0, scratch)
        expect(["prlimit", "--core=0:0", "--as=524288:524288", "--", empty],
               b"unread", 7, 0, scratch)
        count += 2
    print(f"PASS {count} native owning-Result observations, including both payloads and empty sentinel.")


if __name__ == "__main__":
    main()
