"""Derive isolated negative source cases from the canonical typed example."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])

    # Independent decoder confirms the exact fixture and malformed mutation.
    source_bytes = bytearray((65, 194, 162, 226, 130, 172, 240, 159, 152, 128))
    assert source_bytes.decode("utf-8") == "A\u00a2\u20ac\U0001f600"
    source_bytes[2] = 65
    try:
        source_bytes.decode("utf-8")
    except UnicodeDecodeError:
        pass
    else:
        raise AssertionError("malformed fixture unexpectedly decoded")

    # A companion releases a nonempty String directly instead of reversing
    # the conversion. Preserve the same frame checks and denial cleanup.
    start = source.index("        // Transfer the same storage back")
    end = source.index("    vec_drop(bytes);", start)
    direct_drop = (
        source[:start]
        + "        string_drop(text);\n"
          "        if size_ok { if frame_ok { return 42; } }\n"
          "        return 99;\n"
          "    }\n"
        + source[end:]
    )
    (directory / "direct-drop.rb").write_text(direct_drop, encoding="utf-8")

    malformed = replace_once(
        source,
        "let _push2: bool = vec_try_push(&mut bytes, 162);",
        "let _push2: bool = vec_try_push(&mut bytes, 65);",
    )
    # Keep both byte-frame checks exact; the only false assertion must be
    # consumption of a malformed prefix into String.
    for prefix in ("t", "b"):
        malformed = replace_once(
            malformed,
            f"let {prefix}2_ok: bool = {prefix}2 == 162;",
            f"let {prefix}2_ok: bool = {prefix}2 == 65;",
        )
    (directory / "malformed-conversion.rb").write_text(malformed, encoding="utf-8")

    original_move = "let text: String = string_from_verified_utf8(bytes);"
    old = replace_once(
        source, original_move, original_move + "\n        let _old: u64 = vec_len(&bytes);"
    )
    (directory / "old-byte-owner.rb").write_text(old, encoding="utf-8")

    raw = replace_once(
        source, original_move,
        "let mut text: String = string_from_verified_utf8(bytes);"
        "\n        let _bad: bool = vec_try_push(&mut text, 255);",
    )
    (directory / "raw-push-on-string.rb").write_text(raw, encoding="utf-8")

    reverse = "let mut raw: Vec<u8> = string_into_bytes(text);"
    old_text = replace_once(
        source, reverse, reverse + "\n        let _old: u64 = string_byte_len(&text);"
    )
    (directory / "old-string-owner.rb").write_text(old_text, encoding="utf-8")

    dropped = replace_once(
        source, "string_drop(empty_text);",
        "string_drop(empty_text);\n    let _after: u64 = string_byte_len(&empty_text);",
    )
    (directory / "dropped-string.rb").write_text(dropped, encoding="utf-8")


if __name__ == "__main__":
    main()
