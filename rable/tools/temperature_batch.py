#!/usr/bin/env python3
"""Host acceptance adapter: specialize, compile, and run a real Rable batch.

This is not a Rable binary reading stdin. The CLI plumbing remains Python.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

LIB = Path(__file__).resolve().parents[1] / "library"


def reading(text):
    if not re.fullmatch(r"[+-]?[0-9]{1,5}", text):
        raise ValueError(f"expected a decimal i16: {text!r}")
    value = int(text)
    if not -32768 <= value <= 32767:
        raise ValueError(f"out of i16 range: {value}")
    return value


def run_batch(driver, values, low, high):
    used = len(values)
    cells = (values + [0] * 4)[:4]
    with tempfile.TemporaryDirectory() as temp:
        dest = Path(temp)
        for module in ("outcome", "temperature_excursions"):
            shutil.copyfile(LIB / (module + ".rb"), dest / (module + ".rb"))
        prog = dest / "batch.rb"
        prog.write_text(
            "mod outcome;\nmod temperature_excursions;\n"
            "use crate::temperature_excursions::status;\n"
            "#[verified]\n#[total]\nfn main() -> u64 {\n"
            f"    return status({cells},{used},{low},{high});\n}}\n",
            encoding="ascii",
        )
        binary = dest / "batch"
        result = subprocess.run(
            [driver, "build", prog, "-o", binary], text=True, capture_output=True
        )
        if result.returncode:
            raise RuntimeError(f"Rable build failed: {result.stderr or result.stdout}")
        code = subprocess.run([binary], stdin=subprocess.DEVNULL).returncode
    if code == 0:
        return {"status": "clear"}
    if code in (7, 8):
        return {"error": "invalid_count" if code == 7 else "inverted_band"}
    if code in range(1, 7):
        return {"status": "alarm", "direction": "below" if code % 2 else "above",
                "first_index": (code - 1) // 2}
    raise RuntimeError(f"unexpected ELF exit status: {code}")


def self_test(driver):
    clear = {"status": "clear"}

    def alarm(side, index):
        return {"status": "alarm", "direction": side, "first_index": index}

    cases = [
        ([], 2, 8, clear), ([9], 2, 8, clear),
        ([2, 2, 8, 8], 2, 8, clear), ([1, 9, 1, 9], 2, 8, clear),
        ([1, 1, 9, 9], 2, 8, alarm("below", 0)),
        ([-22, 91, 92, 70], 20, 80, alarm("above", 1)),
        ([5, 2, 1, -32768], 2, 8, alarm("below", 2)),
        ([32767, 32767], -32768, 32766, alarm("above", 0)),
        ([0, 0, 0, 0, 0], 2, 8, {"error": "invalid_count"}),
        ([], 8, 2, {"error": "inverted_band"}),
    ]
    for vals, lo, hi, want in cases:
        got = run_batch(driver, vals, lo, hi)
        if got != want:
            raise AssertionError(f"{vals} [{lo},{hi}]: got {got}, expected {want}")
    print(f"{len(cases)} native batch cases passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rable", type=Path, required=True)
    parser.add_argument("--low", type=reading, default=20)
    parser.add_argument("--high", type=reading, default=80)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    driver = args.rable.resolve()
    if args.self_test:
        self_test(driver)
        return 0
    data = sys.stdin.buffer.read(257)
    if len(data) > 256:
        parser.error("input exceeds the 256-byte batch envelope")
    try:
        values = [reading(v) for v in data.decode("ascii").split()]
    except ValueError as exc:
        parser.error(str(exc))
    report = run_batch(driver, values, args.low, args.high)
    print(json.dumps(report))
    return 2 if "error" in report else 0


if __name__ == "__main__":
    sys.exit(main())
