"""One already-linked C/Rable executable, real stdin records and JSON output."""
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def expected(line):
    if len(line) > 16:
        return {"error": "line_too_long"}
    line = line.strip(b" \t\r\v\f")
    tokens = re.split(rb"[ \t\r\v\f]+", line) if line else []
    values = []
    for token in tokens:
        if not re.fullmatch(rb"[+-]?[0-9]{1,5}", token):
            return {"error": "malformed"}
        value = int(token)
        if not -32768 <= value <= 32767:
            return {"error": "out_of_range"}
        values.append(value)
    if len(values) > 4:
        return {"error": "invalid_count"}
    for index, (a, b) in enumerate(zip(values, values[1:])):
        if max(a, b) < 20 or min(a, b) > 80:
            return {"status": "alarm", "direction": "below" if a < 20 else "above",
                    "first_index": index}
    return {"status": "clear"}


def oracle(data):
    lines = data.split(b"\n")
    if lines[-1] == b"":
        lines.pop()
    return [expected(line) for line in lines]


def run(program, data):
    want = oracle(data)
    code = 2 if any("error" in row for row in want) else 0
    # The executable runs with no compiler or Python available on PATH.
    with tempfile.TemporaryDirectory() as work:
        result = subprocess.run(
            [program], input=data, capture_output=True, cwd=work,
            env={"PATH": "", "LC_ALL": "C"}, timeout=30,
        )
    assert result.returncode == code, (result.returncode, result.stderr)
    assert not result.stderr, result.stderr
    got = [json.loads(row) for row in result.stdout.splitlines()]
    assert len(got) == len(want), (len(got), len(want))
    for index, (actual, expected_row) in enumerate(zip(got, want)):
        assert actual == expected_row, (index, actual, expected_row)
    return len(want)


def main():
    program = Path(sys.argv[1]).resolve(strict=True)
    alphabet = (b"-1", b"0", b"20", b"80", b"91")
    ordinary = [b"\t".join(v)
                for n in range(5) for v in itertools.product(alphabet, repeat=n)]
    rows = run(program, b"\n".join(ordinary) + b"\n")
    rows += run(program, b"")
    rows += run(program, b"\n-22 91 92 70\n20 80\n91 92")
    edge = [
        b" \t\r\v\f", b"-32768 -32768", b"32767 32767", b"32768", b"-32769",
        b"+", b"-", b"-0 00000", b"+00000", b"000000", b"12x", b"1\x002",
        b"1\t2\r3\v4", b"0 1 2 3 4", b"0 1 2 3 4 x", b"0 1 2 3 4 -32769",
        b"0 1 2 3 4 5 6 7", b" 0 1 2 3 4 5 6 7", b" " * 16, b" " * 17,
        b"9" * 10000, b"91 92", b"1\xff",
    ]
    rows += run(program, b"\n".join(edge) + b"\n")
    # Replace each of the 16 positions of one framed line by each input byte.
    known = b" -22 91\t92 70   "
    assert len(known) == 16
    mutations = [
        known[:i] + bytes([b]) + known[i+1:]
        for i in range(len(known)) for b in range(256)
    ]
    rows += run(program, b"\n".join(mutations) + b"\n")
    print(f"One hosted raw-line executable: {rows} real input records matched the oracle")


if __name__ == "__main__":
    main()
