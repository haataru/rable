"""Derive path/alloc companion programs and isolated file-profile negatives."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    read = "let status: u8 = file_read_into(&mut reader, &mut bytes, 1, &mut actual);"
    close = "let closed: bool = file_close(reader);\n            vec_drop(bytes);"
    path_push = "let pushed: bool = vec_try_push(&mut path, 97);"
    empty = replace_once(
        replace_once(source, path_push, "let pushed: bool = true;"),
        "vec_try_reserve(&mut path, 1)", "vec_try_reserve(&mut path, 0)",
    )
    err = "        Result::<File, u8>::Err(code) => {\n            vec_drop(path);\n            return 3;\n        }"
    positives = {
        "large-reserve": replace_once(source, "vec_try_reserve(&mut bytes, 1)",
                                      "vec_try_reserve(&mut bytes, 1048576)"),
        "nul-path": replace_once(source, path_push,
                                  "let pushed: bool = vec_try_push(&mut path, 0);"),
        "invalid-utf8-path": replace_once(source, path_push,
                                           "let pushed: bool = vec_try_push(&mut path, 255);"),
        "empty-path": empty,
        "raw-empty-path": replace_once(empty, "if invalid { vec_drop(path); return 6; }",
                                       ""),
    }
    negatives = {
        "stale-file": replace_once(source, close,
            "let closed: bool = file_close(reader);\n"
            "            let again: bool = file_close(reader);\n"
            "            vec_drop(bytes);"),
        "missing-close": replace_once(source, close,
            "let closed: bool = true;\n            vec_drop(bytes);"),
        "file-as-buffer": replace_once(source, close,
            "vec_drop(reader);\n            let closed: bool = true;\n"
            "            vec_drop(bytes);"),
        "moved-file": replace_once(source, "let mut reader: File = f;",
            "let mut reader: File = f;\n            let copy: File = f;"),
        "unshared-path": replace_once(source, "file_open_readonly(&path)",
                                       "file_open_readonly(&mut path)"),
        "closed-path": replace_once(source, "let length: u64 = vec_len(&bytes);",
                                     "let length: u64 = vec_len(&path);"),
        "wrong-file-borrow": replace_once(source, read,
            "let status: u8 = file_read_into(&reader, &mut bytes, 1, &mut actual);"),
        "zero-request": replace_once(source, read,
            "let status: u8 = file_read_into(&mut reader, &mut bytes, 0, &mut actual);"),
        "oversized-request": replace_once(source, read,
            "let status: u8 = file_read_into(&mut reader, &mut bytes, 2, &mut actual);"),
        "aliased-count": replace_once(source, read,
            "let status: u8 = file_read_into(&mut reader, &mut bytes, actual, &mut actual);"),
        "second-read": replace_once(source, read,
            "let extra: u8 = file_read_into(&mut reader, &mut bytes, 1, &mut actual);\n"
            "            " + read),
        "hidden-stdio": replace_once(source, read,
            read + "\n            let sent: bool = io_write_byte(65);"),
        "wrong-bound": replace_once(source, "vec_at(&bytes, 0)", "vec_at(&bytes, 1)"),
        "incomplete-open-result": replace_once(source, err, ""),
        "wrapper-reuse": replace_once(source, "let mut reader: File = f;",
            "let mut reader: File = f;\n            let copy: File = opened;"),
        "false-contract": replace_once(source, "result == 7 || result == 8 || result == 9",
                                        "result == 7 || result == 8"),
    }
    for name, variant in positives.items():
        (directory / f"{name}.rb").write_text(variant, encoding="utf-8")
    for name, variant in negatives.items():
        (directory / f"negative-{name}.rb").write_text(variant, encoding="utf-8")


if __name__ == "__main__":
    main()
