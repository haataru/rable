"""Independent protocol oracle for the real mixed-effect static executable."""
import os
from pathlib import Path
import resource
import subprocess
import sys


def expected(command, deny):
    if command == b"P":
        return 0, b"P"
    if command == b"W":
        return (5, b"N") if deny else (0, b"Y")
    return 4, b"?"


def invoke(program, data, status, output, deny=False, close=()):
    def setup():
        if deny:
            # Matches the bounded allocator's actual Linux denial fixture.
            # Static program entry still runs; the 1 MiB request cannot fit.
            resource.setrlimit(resource.RLIMIT_AS, (512 * 1024, 512 * 1024))
        for fd in close:
            os.close(fd)

    observed = subprocess.run(
        [program],
        input=data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        preexec_fn=setup if deny or close else None,
        timeout=5,
        check=False,
    )
    assert (observed.returncode, observed.stdout) == (status, output), (
        data.hex(), deny, close, status, output, observed.returncode,
        observed.stdout, observed.stderr,
    )


def main():
    program = str(Path(sys.argv[1]).resolve())
    for deny in (False, True):
        for byte in range(256):
            data = bytes([byte])
            status, output = expected(data, deny)
            invoke(program, data, status, output, deny)
        invoke(program, b"", 1, b"", deny)
        invoke(program, b"", 2, b"", deny, close=(0,))
        invoke(program, b"W", 3, b"", deny, close=(1,))
        invoke(program, b"P", 3, b"", deny, close=(1,))
        invoke(program, b"?", 3, b"", deny, close=(1,))
        invoke(program, b"", 1, b"", deny, close=(1,))
        invoke(program, b"P\0W", 0, b"P", deny)
    print("PASS 526 native protocol cases, including all 256 bytes under normal and denied allocation.")


if __name__ == "__main__":
    main()
