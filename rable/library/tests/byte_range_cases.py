"""Generate concrete proof clients from Python's independent slice semantics."""

import random
import sys
from pathlib import Path


MAX_U64 = (1 << 64) - 1


def cases():
    rng = random.Random(0x52414E4745)
    result = []
    # Exhaust every ordered pair, including invalid reversed ranges, for
    # small extents. Include one-past-end and empty boundary intervals.
    for n in range(5):
        original = rng.randbytes(n)
        for start in range(n + 2):
            for end in range(n + 2):
                result.append((original, start, end, rng.randrange(256)))
    # Full admitted extent, odd/even reversals, duplicate bytes, and exact
    # unsigned overflow-adjacent indices. The range must be checked first.
    for original in (bytes(range(4)), bytes([255, 0] * 2),
                     bytes(range(8)), bytes([255, 0] * 4)):
        n = len(original)
        for start, end in [(0, n), (1, n), (1, n - 1), (2, 4), (n, n),
                           (0, 0), (0, n + 1), (n + 1, n), (MAX_U64, MAX_U64),
                           (0, MAX_U64), (MAX_U64, 0)]:
            result.append((original, start, end, rng.randrange(256)))
    return result


def boolean(value):
    return "true" if value else "false"


def emit_case(index, original, start, end, value):
    n = len(original)
    # Backing owner contains independent guard cells outside the actual view.
    initial = bytearray([17]) + original + bytes([91])
    expected_rev = initial.copy()
    expected_fill = initial.copy()
    valid = start <= end <= n
    if valid:
        expected_rev[start + 1:end + 1] = reversed(original[start:end])
        expected_fill[start + 1:end + 1] = bytes([value]) * (end - start)
    values = ", ".join(str(byte) for byte in initial)
    lines = []
    operations = [("fill", expected_fill)]
    if n <= 4:
        operations.append(("reverse", expected_rev))
    for operation, expected in operations:
        name = f"{operation}{index}"
        lines.append(f"    let mut {name}: [u8; {n + 2}] = [{values}];")
        args = f"&mut {name}[1..{n + 1}], {start}, {end}"
        if operation == "fill":
            args += f", {value}"
        lines.append(f"    let {name}_ok: bool = {operation}_range({args});")
        lines.append(f"    assert({name}_ok == {boolean(valid)});")
        for k, byte in enumerate(expected):
            lines.append(f"    assert({name}[{k}] == {byte});")
    return lines


def main():
    directory = Path(sys.argv[1])
    all_cases = cases()
    lines = ["mod byte_ranges;", "use crate::byte_ranges::fill_range;",
             "use crate::byte_ranges::reverse_range;", ""]
    groups = []
    for base in range(0, len(all_cases), 4):
        name = f"cases_{base}"
        groups.append(name)
        lines.extend(["#[verified]", "#[total]", f"fn {name}() -> u64",
                      "    ensures { result == 1 }", "{"])
        for index, case in enumerate(all_cases[base:base + 4]):
            lines.extend(emit_case(index, *case))
        lines.extend(["    return 1;", "}", ""])
    lines.extend(["#[verified]", "#[total]", "fn main() -> u64",
                  f"    ensures {{ result == {len(groups)} }}", "{"])
    lines.append("    let mut total: u64 = 0;")
    for name in groups:
        lines.append(f"    total = total + {name}();")
    lines.append("    return total;")
    lines.extend(["}", ""])
    (directory / "byte_range_cases.rb").write_text("\n".join(lines), encoding="utf-8")
    reverse_count = sum(len(data) <= 4 for data, *_ in all_cases)
    print(f"Generated {len(all_cases)} fill and {reverse_count} reverse cases")


if __name__ == "__main__":
    main()
