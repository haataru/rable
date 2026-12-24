"""Independent protocol oracle for the real mixed-effect static executable."""
from pathlib import Path
import subprocess
import sys


def expected(command, deny):
    if command == b"P":
        return 0, b"P"
    if command == b"W":
        return (5, b"N") if deny else (0, b"Y")
    return 4, b"?"


def invoke(program, data, status, output, deny=False, close=()):
    command = [program]
    if deny:
        # Apply the limit immediately before executing the static target,
        # not while a loaded Python or shell process still needs memory.
        command = ["prlimit", "--as=524288:524288", "--", *command]
    if close:
        # Fixed test-only fd redirections. The shell runs before prlimit
        # and forwards arguments verbatim; no source is interpolated.
        redirection = {(0,): 'exec "$@" 0<&-', (1,): 'exec "$@" 1>&-'}[close]
        command = ["bash", "-c", redirection, "rable-workspace-test", *command]

    observed = subprocess.run(
        command,
        input=data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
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
