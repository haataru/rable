"""Native bounded-stream observations, using controlled local descriptors."""
from pathlib import Path
import fcntl
import os
import subprocess
import sys
import tempfile


def observe(command, data, scratch):
    # A regular scratch file has a shared open-file offset across fork/exec.
    # This observes actual consumption, not the number of attempted EOF reads.
    with tempfile.TemporaryFile(mode="w+b", dir=scratch) as incoming:
        incoming.write(data)
        incoming.seek(0)
        result = subprocess.run(
            command, stdin=incoming, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=5, check=False,
        )
        offset = incoming.tell()
    return result.returncode, result.stdout, offset, result.stderr


def expect(program, data, accepted, scratch):
    status, stdout, offset, stderr = observe([program], data, scratch)
    assert (status, stdout, offset) == (accepted, b"", accepted), (
        program, data.hex(), accepted, status, stdout.hex(), offset, stderr,
    )


def wrong_direction(program, scratch):
    # An actual write-only descriptor passed as stdin gives read an ordinary
    # host error. No arbitrary descriptor is exposed to Rable itself.
    path = scratch / "wrong-direction.bin"
    descriptor = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    try:
        # TemporaryFile(mode="wb") is not sufficient: its underlying OS
        # descriptor may still be O_RDWR. Check the actual access mode.
        with os.fdopen(descriptor, "wb") as outgoing:
            assert fcntl.fcntl(outgoing, fcntl.F_GETFL) & os.O_ACCMODE == os.O_WRONLY
            result = subprocess.run(
                [program], stdin=outgoing, stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, timeout=5, check=False,
            )
    finally:
        path.unlink()
    assert (result.returncode, result.stdout) == (0, b""), (
        program, result.returncode, result.stdout, result.stderr,
    )


def find_allocation_denial(program, scratch):
    # A 64-byte logical reservation maps a page. A normal static process
    # needs substantially less than 512 KiB, so seek a narrow AS window
    # rather than assume the older large-buffer denial limit applies.
    for limit in range(64 * 1024, 512 * 1024 + 1, 4096):
        result = observe(
            ["prlimit", "--core=0:0", f"--as={limit}:{limit}", "--", program], b"A", scratch
        )
        status, stdout, offset, stderr = result
        if status == 0 and stdout == b"" and offset == 0:
            print(f"Native ordinary no-read return at AS limit={limit}, consistent with reservation denial.")
            return True
        if status == 1 and stdout == b"" and offset == 1:
            # Reservation and accepted byte succeeded under this policy.
            continue
        # Too small a limit can prevent exec itself or cause an abnormal
        # startup. Never present that as an ordinary denied reserve.
        if status < 0 or status in (126, 127) or (offset == 0 and stderr.startswith(b"prlimit:")):
            continue
        raise AssertionError((program, limit, result))
    print("NOTE no ordinary native reserve-denial window observed; abnormal startup not counted.")
    return False


def main():
    scratch = Path(sys.argv[1])
    programs = {
        64: str(scratch / "main"),
        3: str(scratch / "bound-3"),
        0: str(scratch / "bound-0"),
    }
    count = 0
    for byte in range(256):
        expect(programs[64], bytes([byte]), 1, scratch)
        count += 1
    for bound, program in programs.items():
        # All-byte and malformed-text data are ordinary raw input. Include
        # exact-limit and extra-after-limit cases so the shared file offset
        # can distinguish one extra data read from a proper guard exit.
        lengths = sorted({0, 1, 2, max(0, bound - 1), bound, bound + 1, bound + 64})
        for n in lengths:
            data = bytes((255 - i) % 256 for i in range(n))
            expect(program, data, min(n, bound), scratch)
            count += 1
        wrong_direction(program, scratch)
        count += 1
    find_allocation_denial(programs[64], scratch)
    print(f"PASS {count} native byte, EOF, exact-bound, over-bound and wrong-direction cases.")


if __name__ == "__main__":
    main()
