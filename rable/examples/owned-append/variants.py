"""Derive isolated negative append cases from the ordinary source program."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    call = "string_try_append(&mut text_output, &text_input)"
    variants = {
        "self-alias": replace_once(source, call,
                                   "string_try_append(&mut text_output, &text_output)"),
        "mixed-owner-types": replace_once(source, call,
                                           "string_try_append(&mut text_output, &raw_input)"),
        "false-denial-contract": replace_once(source, " || result == 21", ""),
        "old-byte-owner": replace_once(
            source,
            "let text_input: String = string_from_verified_utf8(right_bytes);",
            "let text_input: String = string_from_verified_utf8(right_bytes);"
            "\n        let _old: u64 = vec_len(&right_bytes);",
        ),
        "raw-mutation-of-string": replace_once(
            source,
            "let text_ok: bool = " + call + ";",
            "let _raw: bool = vec_try_push(&mut text_output, 255);"
            "\n        let text_ok: bool = " + call + ";",
        ),
    }
    for name, variant in variants.items():
        (directory / f"{name}.rb").write_text(variant, encoding="utf-8")


if __name__ == "__main__":
    main()
