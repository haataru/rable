"""Generate proof clients with independent Python ASCII hexadecimal cases."""

import sys
from pathlib import Path


def array(name, data):
    return f"    let {name}: [u8; {len(data)}] = [{', '.join(map(str, data))}];"


def expected(data):
    if not data:
        return "Err", 1
    if len(data) != 2:
        return "Err", 2
    if any(c not in b"0123456789abcdefABCDEF" for c in data):
        return "Err", 3
    return "Ok", int(data.decode("ascii"), 16)


def parse_case(index, data):
    tag, value = expected(data)
    return [
        array(f"input{index}", data),
        f"    let parsed{index}: Result<u8, u8> = hex_octet(&input{index}[0..{len(data)}]);",
        f"    assert(is_variant(parsed{index}, Result::<u8, u8>::{tag}));",
        f"    assert(payload(parsed{index}, Result::<u8, u8>::{tag}, 0) == {value});",
    ]


def success_case(index, value):
    canonical = f"{value:02x}".encode("ascii")
    # Exercise lowercase, uppercase and both mixed-case forms over the whole
    # value domain. Digit-only positions naturally remain unchanged.
    mixed = (canonical[:1].upper() if value & 1 else canonical[:1]) + (
        canonical[1:].upper() if value & 2 else canonical[1:]
    )
    return [
        f"    let output{index}: [u8; 2] = format_hex_octet({value});",
        f"    assert(output{index}[0] == {canonical[0]});",
        f"    assert(output{index}[1] == {canonical[1]});",
        *parse_case(index, mixed),
    ]


def function(name, body, count):
    return [
        "#[verified]",
        "#[total]",
        f"fn {name}() -> u64",
        f"    ensures {{ result == {count} }}",
        "{",
        *body,
        "}",
        "",
    ]


def emit_client(path, cases):
    lines = [
        "mod outcome;", "mod text;", "use crate::outcome::Result;",
        "use crate::text::hex::hex_octet;", "use crate::text::hex::format_hex_octet;", "",
    ]
    groups = []
    for base in range(0, len(cases), 4):
        body = []
        chunk = cases[base:base + 4]
        for case in chunk:
            body.extend(case)
        name = f"cases_{len(groups)}"
        lines.extend(function(name, [*body, f"    return {len(chunk)};"], len(chunk)))
        groups.append((name, len(chunk)))

    # Small aggregators avoid the language's expression token limit while
    # keeping every independently generated case reachable from main.
    aggregators = []
    for first in range(0, len(groups), 8):
        chunk = groups[first:first + 8]
        count = sum(n for _, n in chunk)
        name = f"group_{len(aggregators)}"
        calls = " + ".join(f"{n}()" for n, _ in chunk)
        lines.extend(function(name, [f"    return {calls};"], count))
        aggregators.append(name)
    calls = " + ".join(f"{n}()" for n in aggregators)
    lines.extend(function("main", [f"    return {calls};"], len(cases)))
    path.write_text("\n".join(lines), encoding="utf-8")


def main():
    directory = Path(sys.argv[1])
    successes = [success_case(i, value) for i, value in enumerate(range(256))]
    malformed = [b"", b"0", b"F", b"0x1", b"abc", b"00" * 32, b"\xff" * 3]
    for invalid in [0, 9, 10, 31, 32, 43, 45, 47, 58, 64, 71, 90, 96, 103, 127, 128, 255]:
        malformed.extend([bytes([invalid, 48]), bytes([48, invalid])])
    malformed.extend([b"??", b"0x", b"+1", b" a", b"f\n"])
    errors = [parse_case(i, data) for i, data in enumerate(malformed)]
    emit_client(directory / "hex_success_cases.rb", successes)
    emit_client(directory / "hex_error_cases.rb", errors)
    print(f"Generated {len(successes)} full-domain octet and {len(errors)} malformed/shape cases")


if __name__ == "__main__":
    main()
