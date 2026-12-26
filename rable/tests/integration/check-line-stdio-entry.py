#!/usr/bin/env python3
"""Exercise the actual bounded-line compiler command in a private directory."""
from pathlib import Path
import subprocess
import sys
import tempfile

if len(sys.argv) != 2 or not __debug__:
    raise SystemExit("usage: python3 check-line-stdio-entry.py RABLE_CLI")

cli = Path(sys.argv[1]).resolve(strict=True)
source = Path(__file__).resolve().parents[2] / "library/temperature_line_compact_stdio.rb"

with tempfile.TemporaryDirectory(prefix="rable-line-entry-") as directory:
    directory = Path(directory)
    executable = directory / "line"
    command = [str(cli), "build-line-stdio", str(source), "-o", str(executable)]
    built = subprocess.run(command, check=True, capture_output=True, timeout=600)
    print(built.stdout.decode(), end="")
    assert b"1863 decoded and 1838 controlled native cases" in built.stdout
    assert b"25 prefix read-error cases model-only" in built.stdout
    original = executable.read_bytes()
    # User-visible one-time binary, not a per-record compiler invocation.
    for data, expected in [(b"91 92\nnext", 2), (b"91 92", 2), (b"20 80\n", 0),
                           (b"", 80), (b"12x\n", 64), (b" " * 17, 67)]:
        result = subprocess.run([str(executable)], input=data, capture_output=True,
                                cwd=directory, env={"PATH": "", "LC_ALL": "C"}, timeout=5)
        assert (result.returncode, result.stdout, result.stderr) == (expected, b"", b""), result
        assert executable.read_bytes() == original
    duplicate = subprocess.run(command, capture_output=True, timeout=5)
    assert duplicate.returncode != 0 and executable.read_bytes() == original
    target = directory / "absent"
    link = directory / "broken-link"
    link.symlink_to(target)
    blocked = subprocess.run([*command[:-1], str(link)], capture_output=True, timeout=5)
    assert blocked.returncode != 0 and link.is_symlink() and link.readlink() == target
    assert not target.exists()
    print("PASS actual build-line-stdio command, six reuse cases, atomic no-clobber and broken symlink guard")
