"""Isolated negatives for source/proof admission of a consuming Result."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    match_start = "                match r {\n"
    err_start = "                    Result::<String, Vec<u8>>::Err(bytes) => {\n"
    match_end = "\n                }\n            }\n            vec_drop(v);"
    assert source.count(err_start) == 1 and source.count(match_end) == 1
    before, remaining = source.split(err_start)
    _, after = remaining.split(match_end)
    incomplete = before + match_end + after
    variants = {
        "old-owner": replace_once(source,
            "let length: u64 = string_byte_len(&text);",
            "let length: u64 = vec_len(&v);"),
        "incomplete-match": incomplete,
        "wrong-payload-type": replace_once(source,
            "let length: u64 = vec_len(&bytes);",
            "let length: u64 = string_byte_len(&bytes);"),
        "wrong-payload-bound": replace_once(source,
            "let first: u8 = vec_at(&bytes, 0);",
            "let first: u8 = vec_at(&bytes, 1);"),
        "wrong-drop": replace_once(source, "string_drop(text);", "vec_drop(text);"),
        "missing-drop": replace_once(source, "vec_drop(bytes);", ""),
        "raw-mutation-text": replace_once(source, "string_drop(text);",
            "let mut text2: String = text;\n"
            "                        let _bad: bool = vec_try_push(&mut text2, 255);\n"
            "                        string_drop(text2);"),
        "duplicate-use": replace_once(source, "vec_drop(bytes);",
            "vec_drop(bytes);\n                        vec_drop(bytes);"),
        "wrapper-copy": replace_once(source, match_start,
            "                let duplicate: Result<String, Vec<u8>> = r;\n" + match_start),
        "wrapper-escape": replace_once(source, match_start,
            "                return r;\n" + match_start),
        "false-contract": replace_once(source,
            "result == 1 || result == 2 || result == 3",
            "result == 1 || result == 3"),
    }
    for name, variant in variants.items():
        (directory / f"negative-{name}.rb").write_text(variant, encoding="utf-8")


if __name__ == "__main__":
    main()
