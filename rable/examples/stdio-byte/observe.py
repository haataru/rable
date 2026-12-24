"""Check the real generated static executable, not a reimplemented algorithm."""
import os
from pathlib import Path
import subprocess
import sys


def expect(command, data, expected_status, expected_stdout, close=()):
    def close_descriptors():
        for descriptor in close:
            os.close(descriptor)

    # Set up ordinary pipes; close the child's selected descriptors only after
    # redirection. The static ELF has no host libc startup that repairs them.
    result = subprocess.run(
        command,
        input=data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        preexec_fn=close_descriptors if close else None,
        timeout=5,
        check=False,
    )
    if result.returncode != expected_status or result.stdout != expected_stdout:
        raise AssertionError(
            (command, data.hex(), close, expected_status, expected_stdout.hex(),
             result.returncode, result.stdout.hex(), result.stderr)
        )
    return result


def main():
    program = str(Path(sys.argv[1]).resolve())
    driver = str(Path(sys.argv[2]).resolve())
    source = str(Path(sys.argv[3]).resolve())

    for byte in range(256):
        data = bytes([byte])
        expect([program], data, 0, data)
    expect([program], b"", 1, b"")
    # Only the first byte is consumed, including NUL and non-UTF-8 values.
    expect([program], b"\0abc\xff", 0, b"\0")
    expect([program], b"", 2, b"", close=(0,))
    expect([program], b"x", 3, b"", close=(1,))
    expect([program], b"", 2, b"", close=(0, 1))
    # With no input, stdout is never touched, even if it is closed.
    expect([program], b"", 1, b"", close=(1,))

    # User-facing run must retain the user's stream routing, emit no prose to
    # stdout, and preserve the ordinary program exit status.
    expect([driver, "run", source], b"\x80", 0, b"\x80")
    expect([driver, "run", source], b"", 1, b"")
    print("PASS 262 native cases (all bytes, EOF, extra input, closed descriptors) and two CLI run cases.")


if __name__ == "__main__":
    main()
