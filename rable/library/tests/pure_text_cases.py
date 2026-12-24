"""Generate pure Rable proof clients using independent Python byte/UTF-8 outcomes."""

import random
import sys
from pathlib import Path


def step(data, index):
    if index == len(data):
        return "End", None
    if index > len(data):
        return "OutOfBounds", None
    for width in range(1, min(4, len(data) - index) + 1):
        try:
            decoded = data[index:index + width].decode("utf-8", errors="strict")
        except UnicodeDecodeError:
            continue
        if len(decoded) == 1:
            return "Scalar", (ord(decoded), index + width)
    return "Invalid", None


def array(name, data, mutable=False):
    binding = "mut " if mutable else ""
    values = ", ".join(str(byte) for byte in data)
    return f"    let {binding}{name}: [u8; {len(data)}] = [{values}];"


def emit_function(index, body):
    return [
        "#[verified]",
        "#[total]",
        f"fn cases_{index}() -> u64",
        "    ensures { result == 1 }",
        "{",
        *body,
        "    return 1;",
        "}",
        "",
    ]


def emit_client(path, imports, groups):
    lines = [*imports, ""]
    for index, body in enumerate(groups):
        lines.extend(emit_function(index, body))
    lines.extend(["#[verified]", "#[total]", "fn main() -> u64",
                  f"    ensures {{ result == {len(groups)} }}", "{"])
    calls = " + ".join(f"cases_{i}()" for i in range(len(groups)))
    lines.extend([f"    return {calls};", "}", ""])
    path.write_text("\n".join(lines), encoding="utf-8")


def utf8_cases():
    # Boundaries between all canonical scalar width domains and the surrogate gap.
    scalar_values = [0, 1, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000,
                     0xFFFF, 0x10000, 0x10FFFF]
    cases = []
    for value in scalar_values:
        encoded = chr(value).encode("utf-8")
        cases.append((b"\xff" + encoded + b"a", 1))
        if len(encoded) > 1:
            cases.append((encoded[:-1], 0))
    for malformed in [b"\x80", b"\xc0\x80", b"\xed\xa0\x80",
                      b"\xf4\x90\x80\x80", b"\xf5\x80\x80\x80",
                      b"\xe0\x9f\xbf", b"\xf0\x8f\xbf\xbf",
                      b"\xe1a\x80", b"\xf0\x90\x80a"]:
        cases.append((malformed, 0))
    cases.extend([(b"", 0), (b"", 1), (b"\xff", 1), (b"a", 2),
                  (b"a", (1 << 64) - 1), (b"a\xc2\xa2", 2),
                  (b"A" * 60 + b"\xf4\x8f\xbf\xbf", 60), (b"A" * 63 + b"\xc2", 63)])
    rng = random.Random(0x5241424C45)
    for _ in range(12):
        data = rng.randbytes(rng.randrange(1, 9))
        cases.append((data, rng.randrange(len(data) + 2)))
    groups = []
    for base in range(0, len(cases), 6):
        lines = []
        for i, (data, offset) in enumerate(cases[base:base + 6]):
            lines.append(array(f"input{i}", data))
            lines.append(f"    let decoded{i}: ScalarStep = utf8_step(&input{i}[0..{len(data)}], {offset});")
            tag, payload = step(data, offset)
            lines.append(f"    assert(is_variant(decoded{i}, ScalarStep::{tag}));")
            if payload is not None:
                lines.append(f"    assert(payload(decoded{i}, ScalarStep::Scalar, 0) == {payload[0]});")
                lines.append(f"    assert(payload(decoded{i}, ScalarStep::Scalar, 1) == {payload[1]});")
        groups.append(lines)
    return groups, len(cases)


def boolean(value):
    return "true" if value else "false"


def bytes_cases():
    cases = [(b"", b"", 0), (b"", b"a", 0), (b"a", b"", 97),
             (b"abc", b"abc", 98), (b"ab", b"abc", 99),
             (b"ab", b"ac", 97), (b"\x00\xff\x00", b"\x00", 0),
             (b"\xff\x00\xff", b"\xff\x00", 255),
             (bytes(range(8)), bytes(range(8)), 7),
             (bytes(range(16)), bytes(range(16)), 15),
             (bytes(range(64)), bytes(range(64)), 63)]
    rng = random.Random(0x42595445)
    for _ in range(12):
        a = rng.randbytes(rng.randrange(1, 9))
        b = a[:rng.randrange(len(a) + 1)]
        if rng.randrange(2):
            b += bytes([rng.randrange(256)])
        target = rng.choice(a) if rng.randrange(2) else rng.randrange(256)
        cases.append((a, b, target))
    groups = []
    for base in range(0, len(cases), 4):
        lines = []
        for i, (a, b, target) in enumerate(cases[base:base + 4]):
            lines.extend([array(f"a{i}", a), array(f"b{i}", b)])
            lines.append(f"    let same{i}: bool = equal(&a{i}[0..{len(a)}], &b{i}[0..{len(b)}]);")
            lines.append(f"    assert(same{i} == {boolean(a == b)});")
            lines.append(f"    let prefix{i}: bool = starts_with(&a{i}[0..{len(a)}], &b{i}[0..{len(b)}]);")
            lines.append(f"    assert(prefix{i} == {boolean(a.startswith(b))});")
            at = a.find(bytes([target]))
            if len(a) <= 16:
                offset = len(a) if at < 0 else at
                lines.append(f"    let offset{i}: u64 = find_offset(&a{i}[0..{len(a)}], {target});")
                lines.append(f"    assert(offset{i} == {offset});")
            if len(a) <= 8:
                lines.append(f"    let found{i}: ByteIndex = find_byte(&a{i}[0..{len(a)}], {target});")
                if at < 0:
                    lines.append(f"    assert(is_variant(found{i}, ByteIndex::None));")
                else:
                    lines.append(f"    assert(is_variant(found{i}, ByteIndex::Some));")
                    lines.append(f"    assert(payload(found{i}, ByteIndex::Some, 0) == {at});")
            # Distinct owners with sentinel cells before/after the copied slice.
            if len(a) <= 8 and len(b) <= 8:
                initial = bytes([17]) + a + bytes([91])
                expected = bytes([17]) + (b if len(a) == len(b) else a) + bytes([91])
                lines.append(array(f"dst{i}", initial, mutable=True))
                lines.append(f"    let copied{i}: bool = copy_from(&mut dst{i}[1..{len(a) + 1}], &b{i}[0..{len(b)}]);")
                lines.append(f"    assert(copied{i} == {boolean(len(a) == len(b))});")
                for k, byte in enumerate(expected):
                    lines.append(f"    assert(dst{i}[{k}] == {byte});")
        groups.append(lines)
    return groups, len(cases)


def main():
    directory = Path(sys.argv[1])
    utf8_groups, utf8_count = utf8_cases()
    emit_client(directory / "utf8_cases.rb",
                ["mod outcome;", "mod text;", "use crate::text::utf8::ScalarStep;",
                 "use crate::text::utf8::utf8_step;"], utf8_groups)
    byte_groups, byte_count = bytes_cases()
    emit_client(directory / "byte_cases.rb",
                ["mod bytes;", "use crate::bytes::ByteIndex;", "use crate::bytes::equal;",
                 "use crate::bytes::starts_with;", "use crate::bytes::find_byte;",
                 "use crate::bytes::find_offset;",
                 "use crate::bytes::copy_from;"], byte_groups)
    print(f"Generated {utf8_count} Unicode cursor and {byte_count} byte sequence cases")


if __name__ == "__main__":
    main()
