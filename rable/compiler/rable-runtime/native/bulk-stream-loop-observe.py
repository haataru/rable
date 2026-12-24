"""Deterministic host oracle for private native repeated short-read fixture."""
from pathlib import Path
import os
import select
import subprocess
import sys
import tempfile

CAPACITY = 32
CHUNK = 8
ACK_FULL = 254
ACK_ERROR = 255


def payload(n, start=0):
    return bytes((i * 197 + 255) & 255 for i in range(start, start + n))


def file_case(program, length, chunk):
    data = payload(length)
    expected_count = min(length, CAPACITY)
    expected_acks = bytes(
        min(chunk, expected_count - offset)
        for offset in range(0, expected_count, chunk)
    )
    terminal = ACK_FULL if expected_count == CAPACITY else 0
    with tempfile.TemporaryFile() as input_file:
        input_file.write(data)
        input_file.seek(0)
        result = subprocess.run(
            [program], stdin=input_file, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=5, check=False,
        )
        consumed = input_file.tell()
    assert result.returncode == expected_count, (length, result.returncode, result.stderr)
    assert consumed == expected_count
    assert result.stdout == expected_acks + bytes([terminal]) + data[:expected_count]


def read_ack(stream, expected):
    # The unbuffered pipe lets select observe each individual byte.
    ready, _, _ = select.select([stream], [], [], 5)
    assert ready, "timed out waiting for short-read acknowledgment"
    actual = stream.read(1)
    assert actual == bytes([expected]), (actual, expected)


def pipe_case(program, chunks, full):
    read_fd, write_fd = os.pipe()
    process = None
    fed = 0
    consumed = 0
    try:
        # Keep a copy of the input pipe read-end in the parent, so at the
        # full bound the exact unconsumed surplus is directly observable.
        process = subprocess.Popen(
            [program], stdin=read_fd, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, bufsize=0,
        )
        assert process.stdout is not None
        for size in chunks:
            data = payload(size, fed)
            assert os.write(write_fd, data) == size
            fed += size
            expected = min(size, CHUNK, CAPACITY - consumed)
            assert 0 < expected <= CHUNK
            read_ack(process.stdout, expected)
            consumed += expected
        if full:
            assert consumed == CAPACITY and fed > consumed
        else:
            assert consumed == fed < CAPACITY

        # No next data response is available after this point.
        os.close(write_fd)
        write_fd = None
        read_ack(process.stdout, ACK_FULL if full else 0)
        assert process.wait(timeout=5) == consumed
        assert process.stdout.read() == payload(consumed)
        assert os.read(read_fd, 1024) == payload(fed - consumed, consumed)
    finally:
        if write_fd is not None:
            os.close(write_fd)
        os.close(read_fd)
        if process is not None and process.poll() is None:
            process.kill()
            process.wait(timeout=5)


def error_after_data(program):
    # A nonblocking pipe with open writer distinguishes EAGAIN from EOF.
    read_fd, write_fd = os.pipe()
    data = payload(5)
    try:
        os.set_blocking(read_fd, False)
        assert os.write(write_fd, data) == len(data)
        result = subprocess.run(
            [program], stdin=read_fd, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=5, check=False,
        )
        assert result.returncode == len(data), result.stderr
        assert result.stdout == bytes([len(data), ACK_ERROR]) + data
        try:
            extra = os.read(read_fd, 1)
        except BlockingIOError:
            pass
        else:
            raise AssertionError(extra)
    finally:
        os.close(read_fd)
        os.close(write_fd)


def main():
    for argument, chunk in zip(sys.argv[1:], (CAPACITY, CHUNK), strict=True):
        program = str(Path(argument).resolve())
        for length in (0, 1, 7, 8, 19, 31, 32, 33, 100):
            file_case(program, length, chunk)

        # Synchronize on the actual count before supplying the next chunk.
        # This deterministically observes repeated short reads, not a
        # single aggregate write to the pipe before the program runs.
        pipe_case(program, [3, 1, 7, 2, 4], False)
        pipe_case(program, [3, 7, 4, 8, 6, 9], True)
        error_after_data(program)
    print("bulk stream loop: exact files, repeated short pipe reads, bound surplus, EOF/error and frames passed")


if __name__ == "__main__":
    main()
