"""Future acceptance observer for supplied embedded-path Rable ELFs.

No source compilation. Do not execute until the file validator profile
is separately admitted. Only files within a private scratch directory
are supplied to the programs.
"""
from pathlib import Path
import os
import subprocess
import sys
import tempfile


def expected(data, bound):
    if len(data) > bound:
        return 4
    try:
        data.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return 1
    return 0


def run(program, cwd):
    result = subprocess.run(
        [program], cwd=cwd, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=5, check=False,
    )
    assert result.stdout == b"" and result.stderr == b"", result
    return result.returncode


def file_identity(path):
    stat = path.stat()
    # Ignore atime, which a read-only open/read may legally update.
    return stat.st_dev, stat.st_ino, stat.st_mode, stat.st_size, stat.st_mtime_ns


def check_data(program, cwd, bound, data):
    path = cwd / "input.txt"
    path.write_bytes(data)
    before = file_identity(path)
    try:
        actual = run(program, cwd)
        assert actual == expected(data, bound), (bound, data.hex(), actual)
        assert file_identity(path) == before and path.read_bytes() == data
        assert set(cwd.iterdir()) == {path}
    finally:
        path.unlink()


def check_open_failures(program, cwd):
    path = cwd / "input.txt"
    assert not path.exists()
    assert run(program, cwd) == 3
    assert not list(cwd.iterdir())

    path.mkdir()
    try:
        assert run(program, cwd) == 3
        assert path.is_dir() and not list(path.iterdir())
        assert set(cwd.iterdir()) == {path}
    finally:
        path.rmdir()

    # Link only to another file also created inside this private scratch
    # directory. The trusted regular-file profile rejects final symlinks.
    target = cwd / "owned-target"
    target.write_bytes(b"fixture")
    before = file_identity(target)
    path.symlink_to(target.name)
    try:
        assert run(program, cwd) == 3
        assert path.is_symlink() and os.readlink(path) == target.name
        assert file_identity(target) == before and target.read_bytes() == b"fixture"
        assert set(cwd.iterdir()) == {path, target}
    finally:
        path.unlink()
        target.unlink()
    return 3


def main():
    if len(sys.argv) != 4:
        raise SystemExit("usage: future-observe.py N0_EXE N64_EXE N4096_EXE")
    programs = {bound: str(Path(arg).resolve())
                for bound, arg in zip((0, 64, 4096), sys.argv[1:])}
    count = 0
    with tempfile.TemporaryDirectory() as directory:
        cwd = Path(directory).resolve()
        for value in range(256):
            check_data(programs[64], cwd, 64, bytes([value]))
            count += 1
        for bound, program in programs.items():
            samples = {
                b"", b"\x00", b"\xc2\xa2", b"\xe2\x82\xac",
                b"\xf0\x9f\x98\x80", b"\xff", b"\xc0\x80",
                b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xe2\x82",
                b"A" * bound, b"A" * (bound + 1),
                b"A" * max(0, bound - 1),
            }
            if bound:
                samples.add(b"A" * (bound - 1) + b"\xff")
            if bound >= 3:
                samples.add(b"A" * (bound - 3) + b"\xe2\x82\xac")
                samples.add(b"A" * (bound - 2) + b"\xe2\x82")
            for data in sorted(samples, key=lambda item: (len(item), item)):
                check_data(program, cwd, bound, data)
                count += 1
            count += check_open_failures(program, cwd)
    print(f"PASS {count} concrete read-only file-validator observations.")


if __name__ == "__main__":
    main()
