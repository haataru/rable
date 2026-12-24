"""Independent native observations for embedded-path readonly file fixtures."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile


def identity(path):
    stat = path.stat()
    # Read-only access may update atime; this isn't a content mutation.
    return stat.st_dev, stat.st_ino, stat.st_mode, stat.st_size, stat.st_mtime_ns


def invoke(command, cwd, expected):
    result = subprocess.run(
        command, cwd=cwd, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=5, check=False,
    )
    assert (result.returncode, result.stdout, result.stderr) == (
        expected, b"", b""
    ), (command, expected, result)


def data_code(data):
    if not data:
        return 1
    if data[0] == 65:
        return 0
    return 8 if data[0] == 0 else 9


def check_data(command, cwd, data, expected):
    path = cwd / "a"
    path.write_bytes(data)
    before = identity(path)
    try:
        invoke(command, cwd, expected)
        assert identity(path) == before and path.read_bytes() == data
        assert set(cwd.iterdir()) == {path}
    finally:
        path.unlink()


def open_failures(program, cwd):
    path = cwd / "a"
    assert not list(cwd.iterdir())
    invoke([program], cwd, 3)
    assert not list(cwd.iterdir())
    path.mkdir()
    try:
        invoke([program], cwd, 3)
        assert path.is_dir() and not list(path.iterdir())
        assert set(cwd.iterdir()) == {path}
    finally:
        path.rmdir()
    # The final symlink references only an owned scratch file, never
    # a real user file. The regular-file policy rejects this path.
    target = cwd / "owned-target"
    target.write_bytes(b"A")
    before = identity(target)
    path.symlink_to(target.name)
    try:
        invoke([program], cwd, 3)
        assert path.is_symlink() and os.readlink(path) == target.name
        assert identity(target) == before and target.read_bytes() == b"A"
        assert set(cwd.iterdir()) == {path, target}
    finally:
        path.unlink()
        target.unlink()
    return 3


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: observe.py /absolute/path/to/generated-executables")
    directory = Path(sys.argv[1]).resolve()
    names = ("main", "large-reserve", "nul-path", "invalid-utf8-path",
             "empty-path", "raw-empty-path")
    programs = {name: str(directory / name) for name in names}
    count = 0
    with tempfile.TemporaryDirectory() as scratch:
        cwd = Path(scratch).resolve()
        for value in range(256):
            data = bytes([value]) + b"unread"
            check_data([programs["main"]], cwd, data, data_code(data))
            count += 1
        for data in (b"", b"A", b"\x00", b"\xff"):
            check_data([programs["main"]], cwd, data, data_code(data))
            count += 1
        count += open_failures(programs["main"], cwd)
        for name in ("nul-path", "invalid-utf8-path", "empty-path", "raw-empty-path"):
            expected = 3 if name == "raw-empty-path" else 6
            check_data([programs[name]], cwd, b"A", expected)
            count += 1
        # The large companion keeps the actual request at one byte, but
        # needs a full 1 MiB reservation after open. Exercise ordinary
        # denial with the same local file remaining intact; do not infer
        # explicit close count from process teardown.
        large = programs["large-reserve"]
        tight = ["prlimit", "--core=0:0", "--as=1572864:1572864", "--", large]
        denied = ["prlimit", "--core=0:0", "--as=524288:524288", "--", large]
        for data in (b"", b"A", b"\xff"):
            check_data(tight, cwd, data, data_code(data))
            check_data(denied, cwd, data, 5)
            count += 2
    print(f"PASS {count} concrete read-only file source observations.")


if __name__ == "__main__":
    main()
