"""Exercise one already-linked hosted x86-64 executable without Rable or Python at runtime."""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def run(program, data, expected, code=0, args=()):
    # An empty work directory and no PATH: no recompilation per record.
    with tempfile.TemporaryDirectory() as work:
        result = subprocess.run(
            [program, *args], input=data, capture_output=True, cwd=work,
            env={"PATH": "", "LC_ALL": "C"}, timeout=10,
        )
    if result.returncode != code:
        raise AssertionError((result.returncode, result.stderr, result.stdout[:200]))
    actual = [json.loads(row) for row in result.stdout.splitlines()]
    if actual != expected:
        raise AssertionError((actual, expected))


def oracle(values, low, high):
    if len(values) > 4:
        return {"error": "invalid_count"}
    if low > high:
        return {"error": "inverted_band"}
    for index, (a, b) in enumerate(zip(values, values[1:])):
        if max(a, b) < low or min(a, b) > high:
            return {"status": "alarm", "direction": "below" if a < low else "above",
                    "first_index": index}
    return {"status": "clear"}


def main():
    program = Path(sys.argv[1]).resolve(strict=True)
    alphabet = (-32768, 20, 50, 80, 32767)
    batches = [v for n in range(5) for v in itertools.product(alphabet, repeat=n)]
    rows = [" ".join(map(str, v)) for v in batches]
    # One process handles every batch; batching never leaks history across lines.
    run(program, ("\n".join(rows) + "\n").encode(),
        [oracle(v, 20, 80) for v in batches])
    run(program, b"", [])
    run(program, b"+0019\t-32768\r\n-22 91 92 70",
        [oracle([19, -32768], 20, 80), oracle([-22, 91, 92, 70], 20, 80)])
    run(program, b"\n1 2 3 4 5\n", [{"error": "inverted_band"}, {"error": "invalid_count"}],
        2, ["10", "-10"])
    run(program, b" " * 256 + b"\n" + b" " * 257 + b"\n" + b"81 82",
        [oracle([], 20, 80), {"error": "line_too_long"}, oracle([81, 82], 20, 80)], 2)
    invalid = [b"-", b"+32768", b"1\x002", b"1.0", b"-32769", b"000001", b"\xff"]
    run(program, b"\n".join(invalid) + b"\n+32767 -32768\n",
        [{"error": "invalid_reading"}] * len(invalid) + [oracle([32767, -32768], 20, 80)], 2)
    run(program, b"", [], 2, ["00x", "20"])
    run(program, b"", [], 2, ["10"])
    print(f"One hosted executable, {len(batches)} chronological batches plus text and error fixtures")


if __name__ == "__main__":
    main()
