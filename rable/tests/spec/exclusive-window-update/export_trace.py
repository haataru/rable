"""Deterministic pure input/post-state rows for the independent typed model."""
from pathlib import Path
import sys
from oracle import CAP, MAX_U64, copy_marker, replace_child, replace_window


def hex_bytes(value):
    return value.hex() if value else "-"


def row(op, before, args, result, after):
    return "|".join((op, hex_bytes(before), ",".join(map(str, args)),
                     str(result), hex_bytes(after)))


def rows():
    for length in range(CAP + 1):
        parent = bytes((31*i + 17 + length) & 255 for i in range(length))
        cases = {
            (0, length, 0), (0, length, 1),
            (0, length, max(0, length - 2)),
            (0, length, max(0, length - 1)),
            (0, length, length), (0, length, MAX_U64),
            (length, length, 0), (length, 0, 0),
            (0, length + 1, 0), (0, MAX_U64, 0),
            (MAX_U64, MAX_U64, 0), (MAX_U64, 0, 0),
            (length//2, length, 0),
            (length//2, length, max(0, length-length//2-2)),
            (length//2, length, max(0, length-length//2-1)),
        }
        for lo, hi, offset in sorted(cases):
            high = (255 - lo - length) & 255
            low = (73 * offset + hi) & 255
            result, after = replace_window(parent, lo, hi, offset, high, low)
            yield row("replace", parent, (lo, hi, offset, high, low), result, after)
        for end in sorted({0, length//2, length}):
            after = replace_child(parent, end, end, b"")
            yield row("empty", parent, (end,), length, after)
        if length:
            for position in sorted({0, length//2, length-1}):
                after = copy_marker(parent, position)
                yield row("marker", parent, (position,), "-", after)


def main():
    target = Path(sys.argv[1])
    content = "\n".join(rows()) + "\n"
    if "--check" in sys.argv[2:]:
        assert target.read_text(encoding="utf-8") == content
    else:
        target.write_text(content, encoding="utf-8", newline="\n")
    print(f"{content.count(chr(10))} deterministic pure before/after rows")


if __name__ == "__main__":
    main()
