#!/usr/bin/env python3
"""Exercise the published bounded line-report command in a private temporary directory."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (2, 3) or (
    len(sys.argv) == 3 and sys.argv[2] not in ("--raw-only", "--temperature-only")
):
    raise SystemExit("usage: python3 check-line-report-entry.py RABLE_CLI [--raw-only|--temperature-only]")

cli = Path(sys.argv[1]).resolve(strict=True)
root = Path(__file__).resolve().parents[2]
mode = sys.argv[2] if len(sys.argv) == 3 else None


def build(source, directory):
    executable = directory / "report"
    command = [str(cli), "build-line-report", str(source), "-o", str(executable)]
    built = subprocess.run(command, cwd=directory, check=True, capture_output=True, timeout=1200)
    print(built.stdout.decode(), end="")
    assert b"1863 decoded completed reports" in built.stdout
    assert b"1838 controlled native completed reports" in built.stdout
    assert b"25 prefix read-error cases model-only" in built.stdout
    for label in (b"modeled write failures", b"modeled incomplete write schedules", b"controlled initial write errors"):
        match = re.search(rb"(\d+) " + label, built.stdout)
        assert match and int(match.group(1)) > 0, (label, built.stdout)
    original = executable.read_bytes()
    assert original[:6] == b"\x7fELF\x02\x01" and original[16:20] == b"\x02\x00\x3e\x00"
    return command, executable, original


def observe(executable, original, directory, data, status, stdout, consumed, *, read_error=False, write_error=False):
    # The parent's seekable descriptor shares the child's input file offset.
    # This observes actual framing, including an unread suffix, not merely output.
    input_path, output_path = directory / "stdin", directory / "stdout"
    input_path.write_bytes(data)
    output_path.write_bytes(b"")
    if read_error:
        assert data == b"", "only an initial read error is physically controlled"
    with input_path.open("wb" if read_error else "rb") as inp, output_path.open("rb" if write_error else "wb") as out:
        result = subprocess.run([str(executable)], stdin=inp, stdout=out, stderr=subprocess.PIPE,
                                cwd=directory, env={"PATH": "", "LC_ALL": "C"}, timeout=5)
        assert inp.tell() == consumed, (data, inp.tell(), consumed)
    assert (result.returncode, output_path.read_bytes(), result.stderr) == (status, stdout, b""), (data, result, stdout)
    assert executable.read_bytes() == original


def no_clobber(command, executable, original, directory):
    duplicate = subprocess.run(command, cwd=directory, capture_output=True, timeout=5)
    assert duplicate.returncode != 0 and not duplicate.stdout and executable.read_bytes() == original
    absent = directory / "absent"
    link = directory / "broken-link"
    link.symlink_to(absent)
    blocked = subprocess.run([*command[:-1], str(link)], cwd=directory, capture_output=True, timeout=5)
    assert blocked.returncode != 0 and not blocked.stdout and link.is_symlink() and link.readlink() == absent
    assert not absent.exists()


with tempfile.TemporaryDirectory(prefix="rable-line-report-entry-") as temporary:
    directory = Path(temporary)
    if mode != "--temperature-only":
        raw = directory / "echo"
        raw.mkdir()
        command, exe, original = build(root / "examples/line-report/raw_echo.rb", raw)
        # Includes zero, high-bit bytes and both packed words, but no delimiter.
        full = bytes((0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 252, 253, 254, 255))
        rows = [
            (b"", 2, b"", 0), (b"\nnext", 0, b"", 1),
            (b"abc", 1, b"abc", 3), (b"abc\nnext", 0, b"abc", 4),
            (full, 1, full, 16), (full + b"\nnext", 0, full, 17),
            (full + b"Xnext", 3, full, 17),
        ]
        for row in rows:
            observe(exe, original, raw, *row)
        observe(exe, original, raw, b"", 4, b"", 0, read_error=True)
        # No write is attempted for a zero-length report, even on a read-only fd.
        observe(exe, original, raw, b"", 2, b"", 0, write_error=True)
        observe(exe, original, raw, b"abc\nnext", 255, b"", 4, write_error=True)
        no_clobber(command, exe, original, raw)
        print("PASS generic raw echo: ten exact public native observations, zero-length/no-write, write-failure status and atomic no-clobber")
    if mode != "--raw-only":
        temperature = directory / "temperature"
        temperature.mkdir()
        command, exe, original = build(root / "library/temperature_line_output_example.rb", temperature)
        for row in [
            (b"91 92\nnext", 2, b"above 0\n", 6),
            (b"91 92", 2, b"above 0\n", 5),
            (b"20 80\n", 0, b"clear\n", 6),
            (b"", 80, b"empty eof\n", 0),
            (b"12x\n", 64, b"malformed\n", 4),
            (b" " * 17 + b"tail", 67, b"line too long\n", 17),
        ]:
            observe(exe, original, temperature, *row)
        observe(exe, original, temperature, b"", 81, b"read error\n", 0, read_error=True)
        observe(exe, original, temperature, b"91 92\nnext", 255, b"", 6, write_error=True)
        no_clobber(command, exe, original, temperature)
        print("PASS temperature report: eight exact public native observations, reuse, read/write errors and atomic no-clobber")
