"""Transport observer for supplied native bulk pilot binaries.

No source is compiled here. The program under test returns length only:
real exit observations are low-byte counts, never proof of its internal
initialized data. Exact byte-frame evidence belongs to independent model
and private runtime checks while that storage is still live.
"""
import errno
import fcntl
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import time


def expect(result, expected, context):
    assert (result.returncode, result.stdout, result.stderr) == (expected & 255, b"", b""), (
        context, expected, result.returncode, result.stdout, result.stderr,
    )


def regular_file(program, bound, data, scratch):
    with tempfile.TemporaryFile(mode="w+b", dir=scratch) as incoming:
        incoming.write(data)
        incoming.seek(0)
        result = subprocess.run(
            [program], stdin=incoming, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=5, check=False,
        )
        accepted = min(bound, len(data))
        expect(result, accepted, ("file", bound, len(data)))
        # Shared file offset is full-width evidence of consumption, even
        # when only the return's low byte is visible to Unix.
        assert incoming.tell() == accepted, (bound, len(data), incoming.tell())


def pipe_surplus(program, bound):
    # Ordinary byte-stream pipe: do not use packet-mode for a request
    # smaller than a packet, which could discard the packet's tail.
    data = bytes(range(bound)) + b"\xe2\x82\xac\xff!"
    read_fd, write_fd = os.pipe()
    try:
        assert os.write(write_fd, data) == len(data)
        result = subprocess.run(
            [program], stdin=read_fd, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=5, check=False,
        )
        expect(result, bound, ("ordinary pipe surplus", bound))
        os.close(write_fd)
        write_fd = None
        chunks = []
        while chunk := os.read(read_fd, 4096):
            chunks.append(chunk)
        assert b"".join(chunks) == data[bound:], (bound, chunks)
    finally:
        os.close(read_fd)
        if write_fd is not None:
            os.close(write_fd)


def pipe_error_after_short_prefix(program):
    # A short data response containing an incomplete scalar, immediately
    # followed by a real EAGAIN error, not EOF: the writer remains open.
    data = b"A\xe2\x82"
    read_fd, write_fd = os.pipe()
    try:
        os.set_blocking(read_fd, False)
        assert os.write(write_fd, data) == len(data)
        result = subprocess.run(
            [program], stdin=read_fd, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=5, check=False,
        )
        expect(result, len(data), "short data followed by EAGAIN")
        try:
            os.read(read_fd, 1)
        except BlockingIOError:
            pass
        else:
            raise AssertionError("expected open, empty nonblocking pipe")
    finally:
        os.close(read_fd)
        os.close(write_fd)


def packet_mode_split_utf8(program):
    # Deterministic short successful reads: Linux packet-mode pipe keeps
    # writes <= PIPE_BUF as separate packets. With N=64 every packet is
    # smaller than remaining; never use this mode to test surplus bytes.
    packets = [b"A\xe2", b"\x82", b"\xac\xf0", b"\x9f\x98", b"\x80"]
    payload = b"".join(packets)
    assert payload.decode("utf-8") == "A\u20ac\U0001f600"
    if not hasattr(os, "O_DIRECT"):
        print("NOTE packet-mode pipe unavailable; split-scalar transport case skipped.")
        return False
    try:
        read_fd, write_fd = os.pipe2(os.O_DIRECT)
    except OSError as error:
        if error.errno in (errno.EINVAL, errno.ENOSYS, errno.EOPNOTSUPP):
            print("NOTE packet-mode pipe unsupported by host; split-scalar transport case skipped.")
            return False
        raise
    process = None
    try:
        process = subprocess.Popen(
            [program], stdin=read_fd, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        os.close(read_fd)
        read_fd = None
        os.set_blocking(write_fd, False)
        deadline = time.monotonic() + 5
        for packet in packets:
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise TimeoutError("sending packet-mode chunks")
                try:
                    written = os.write(write_fd, packet)
                except BlockingIOError:
                    select.select([], [write_fd], [], remaining)
                    continue
                assert written == len(packet)
                break
        os.close(write_fd)
        write_fd = None
        stdout, stderr = process.communicate(timeout=5)
        assert (process.returncode, stdout, stderr) == (len(payload), b"", b""), (
            "split UTF-8 packets", process.returncode, stdout, stderr,
        )
        return True
    finally:
        if read_fd is not None:
            os.close(read_fd)
        if write_fd is not None:
            os.close(write_fd)
        if process is not None and process.poll() is None:
            process.kill()
            process.communicate()


def wrong_direction(program, scratch):
    path = scratch / "wrong-direction.bin"
    descriptor = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    try:
        with os.fdopen(descriptor, "wb") as writer:
            assert fcntl.fcntl(writer, fcntl.F_GETFL) & os.O_ACCMODE == os.O_WRONLY
            result = subprocess.run(
                [program], stdin=writer, stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, timeout=5, check=False,
            )
        expect(result, 0, "ordinary wrong-direction read error")
    finally:
        path.unlink()


def find_allocation_denial(program, scratch):
    # The fixture has a positive reservation. Probe only a bounded window
    # and keep the input cursor visible, so abnormal loader startup cannot
    # be misreported as an ordinary no-read allocation denial.
    for limit in range(64 * 1024, 512 * 1024 + 1, 4096):
        with tempfile.TemporaryFile(mode="w+b", dir=scratch) as incoming:
            incoming.write(b"A")
            incoming.seek(0)
            result = subprocess.run(
                ["prlimit", "--core=0:0", f"--as={limit}:{limit}", "--", program],
                stdin=incoming, stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, timeout=5, check=False,
            )
            offset = incoming.tell()
        observation = (result.returncode, result.stdout, result.stderr, offset)
        if observation == (0, b"", b"", 0):
            print(f"Native ordinary no-read return at AS limit={limit}, consistent with reservation denial.")
            return
        if observation == (1, b"", b"", 1):
            continue
        if offset == 0 and (
            result.returncode < 0 or result.returncode in (126, 127)
            or result.stderr.startswith(b"prlimit:")
        ):
            continue
        raise AssertionError((program, limit, observation))
    print("NOTE no ordinary native reserve-denial window observed; abnormal startup not counted.")


def main():
    if len(sys.argv) != 4:
        raise SystemExit("usage: observe-native.py N64_EXE N0_EXE N4096_EXE")
    programs = {64: str(Path(sys.argv[1]).resolve()), 0: str(Path(sys.argv[2]).resolve()),
                4096: str(Path(sys.argv[3]).resolve())}
    count = 0
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        for byte in range(256):
            regular_file(programs[64], 64, bytes([byte]), scratch)
            count += 1
        for bound, program in programs.items():
            lengths = {0, 1, 3, 8, max(0, bound - 1), bound, bound + 1, bound + 9}
            if bound == 4096:
                lengths.update((255, 256, 257, 1024))
            for length in sorted(lengths):
                data = bytes((255 - i) % 256 for i in range(length))
                regular_file(program, bound, data, scratch)
                count += 1
            wrong_direction(program, scratch)
            count += 1
        for bound in (0, 64):
            pipe_surplus(programs[bound], bound)
            count += 1
        pipe_error_after_short_prefix(programs[64])
        count += 1
        if packet_mode_split_utf8(programs[64]):
            count += 1
        find_allocation_denial(programs[4096], scratch)
    print(f"PASS {count} concrete native bulk-pilot transport cases (prefix content remains model/runtime evidence).")


if __name__ == "__main__":
    main()
