"""Local-only fixtures for the native read-only file capability ABI."""
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


def main():
    directory = Path(sys.argv[1]).resolve()
    # The executable sees no external or private user files: only an
    # isolated temporary directory on the test filesystem.
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        a = root / "good-a"
        b = root / "good-b"
        data = {
            a: bytes([0, 255, 42, 128, 65, 66, 67]),
            b: bytes([9, 8, 7]),
            root / os.fsdecode(b"raw-\xff"): bytes([17]),
        }
        for file, contents in data.items():
            file.write_bytes(contents)
            file.chmod(0o444)
        (root / "directory").mkdir()
        os.mkfifo(root / "fifo")
        (root / "symlink").symlink_to("good-a")
        unreadable = root / "unreadable"
        unreadable.write_bytes(b"local test only")
        unreadable.chmod(0)
        # Permission-denial case is meaningful only on non-root execution.
        assert os.geteuid() != 0, "run native file fixture as an unprivileged user"
        snapshots = {file: (contents, stat.S_IMODE(file.stat().st_mode))
                     for file, contents in data.items()}
        for name, limit in [("normal", 32), ("fd_denied", 5), ("read_error", 32)]:
            result = subprocess.run(
                ["prlimit", f"--nofile={limit}:{limit}", "--", str(directory / name)],
                cwd=work, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, timeout=5, check=False,
            )
            assert result.returncode == 0, (name, result.returncode, result.stderr)
            assert not result.stdout
        for file, (contents, mode) in snapshots.items():
            assert file.read_bytes() == contents
            assert stat.S_IMODE(file.stat().st_mode) == mode
        unreadable.chmod(0o600)
    print("native readonly file capability: local regular-file reads, exact prefix/offsets, stale handles, FD cleanup, kernel read denial passed")


if __name__ == "__main__":
    main()
