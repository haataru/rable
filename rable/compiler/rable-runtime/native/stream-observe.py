"""Exercise actual Linux descriptors for the native bounded stream ABI."""
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def run(argv, **kwargs):
    completed = subprocess.run(argv, timeout=5, check=False, **kwargs)
    assert completed.returncode == 0, (argv, completed.returncode, completed.stderr)
    return completed


def all_bytes(fd):
    chunks = []
    while (chunk := os.read(fd, 16384)):
        chunks.append(chunk)
    return b"".join(chunks)


def main():
    directory = Path(sys.argv[1]).resolve()

    def binary(name):
        return str(directory / name)

    normal = binary("normal")
    expected = b"\x00\xff"
    observed = run([normal], input=expected, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert observed.stdout == expected
    # Regular file input and output: short read then EOF.
    with tempfile.TemporaryFile() as input_file, tempfile.TemporaryFile() as output_file:
        input_file.write(expected)
        input_file.seek(0)
        run([normal], stdin=input_file, stdout=output_file, stderr=subprocess.PIPE)
        output_file.seek(0)
        assert output_file.read() == expected

    # Short nonblocking read with the writer still open, then EAGAIN.
    read_fd, write_fd = os.pipe()
    try:
        os.set_blocking(read_fd, False)
        assert os.write(write_fd, expected) == len(expected)
        observed = run([binary("nonblock_read")], stdin=read_fd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert observed.stdout == expected
    finally:
        os.close(read_fd)
        os.close(write_fd)

    read_error = binary("read_error")
    write_error = binary("write_error")
    # Closed descriptor and descriptor opened in the wrong direction.
    assert run(
        ["bash", "-c", 'exec "$1" 0<&-', "rable-stream", read_error],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    ).stdout == b""
    with tempfile.TemporaryDirectory() as tmp:
        path = str(Path(tmp) / "wrong-direction")
        write_only = os.open(path, os.O_CREAT | os.O_WRONLY, 0o600)
        try:
            assert run([read_error], stdin=write_only, stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout == b""
        finally:
            os.close(write_only)
        read_only = os.open(path, os.O_RDONLY)
        try:
            run([write_error], stdout=read_only, stderr=subprocess.PIPE)
        finally:
            os.close(read_only)
    assert run(
        ["bash", "-c", 'exec "$1" 1>&-', "rable-stream", write_error],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    ).stdout == b""
    with open("/dev/full", "wb") as full:
        run([write_error], stdout=full, stderr=subprocess.PIPE)

    # Empty nonblocking pipe with open writer: ordinary read error.
    read_fd, write_fd = os.pipe()
    try:
        os.set_blocking(read_fd, False)
        assert run([read_error], stdin=read_fd, stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout == b""
    finally:
        os.close(read_fd)
        os.close(write_fd)

    # Force one-page pipe capacity so the positive partial write has an
    # exactly known actual count; leave the read end open but do not drain
    # it until the process exits.
    read_fd, write_fd = os.pipe()
    try:
        capacity = fcntl.fcntl(write_fd, fcntl.F_SETPIPE_SZ, 4096)
        assert capacity == 4096
        os.set_blocking(write_fd, False)
        run([binary("partial_write")], stdout=write_fd, stderr=subprocess.PIPE)
        os.close(write_fd)
        write_fd = None
        observed = all_bytes(read_fd)
        assert observed == bytes((i & 255) for i in range(3, 3 + capacity))
    finally:
        os.close(read_fd)
        if write_fd is not None:
            os.close(write_fd)

    # Full nonblocking pipe: write returns ordinary EAGAIN; no new
    # externally visible bytes appear, and the harness checks its owner.
    read_fd, write_fd = os.pipe()
    try:
        capacity = fcntl.fcntl(write_fd, fcntl.F_SETPIPE_SZ, 4096)
        os.set_blocking(write_fd, False)
        filled = b"X" * capacity
        assert os.write(write_fd, filled) == capacity
        run([write_error], stdout=write_fd, stderr=subprocess.PIPE)
        os.close(write_fd)
        write_fd = None
        assert all_bytes(read_fd) == filled
    finally:
        os.close(read_fd)
        if write_fd is not None:
            os.close(write_fd)

    print("native stream ABI: file/pipe short read, EOF, EAGAIN, partial write, descriptor errors and frames passed")


if __name__ == "__main__":
    main()
