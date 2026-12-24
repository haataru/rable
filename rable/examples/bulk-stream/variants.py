"""Produce exact-bound programs and isolated, well-formed near misses."""
from pathlib import Path
import re
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    for n in (0, 64):
        (directory / f"bound-{n}.rb").write_text(
            re.sub(r"\b4096\b", str(n), source), encoding="utf-8"
        )

    request = "let requested: u64 = 4096 - total;"
    read = "let status: u8 = io_read_into(&mut v, requested, &mut actual);"
    variants = {
        "wrong-increment": replace_once(source, "total = total + actual;",
                                        "total = total + requested;"),
        "wrong-guard": replace_once(source, "while total < 4096",
                                    "while total <= 4096"),
        "zero-request": replace_once(source, request, "let requested: u64 = 0;"),
        "oversized-request": replace_once(source, request,
                                          "let requested: u64 = 4097 - total;"),
        "wrong-capacity": replace_once(source, "vec_try_reserve(&mut v, 4096)",
                                       "vec_try_reserve(&mut v, 4095)"),
        "unsupported-capacity": re.sub(r"\b4096\b", "4097", source),
        "wrong-count-type": replace_once(source, "let mut actual: u64 = 0;",
                                         "let mut actual: u8 = 0;"),
        "count-alias": replace_once(source, read,
                                     "let status: u8 = io_read_into(&mut v, requested, &mut total);"),
        "wrong-status-test": replace_once(source, "let good: bool = status == 0;",
                                           "let good: bool = status == 1;"),
        "increment-on-error": replace_once(source, "            } else {\n                break;",
                                            "            } else {\n"
                                            "                total = total + actual;\n"
                                            "                break;"),
        "missing-prefix-invariant": replace_once(
            source,
            "            invariant { proof_matches_successful_reads(&v) }\n",
            "",
        ),
        "missing-attempt-invariant": replace_once(
            source, "            invariant { proof_read_count() <= total }\n", "",
        ),
        "wrong-decreases": replace_once(source, "decreases { 4096 - total }",
                                        "decreases { total }"),
        "extra-read": replace_once(
            source, read,
            read + "\n            let _extra: u8 = io_read_into(&mut v, requested, &mut actual);",
        ),
        "hidden-output": replace_once(
            source, read, read + "\n            let _sent: bool = io_write_byte(42);",
        ),
        "missing-drop": replace_once(
            source, "        vec_drop(v);\n        return length;", "        return length;",
        ),
        "unsupported-totality": replace_once(source, "#[verified]", "#[verified]\n#[total]"),
        "runtime-ghost": replace_once(source, "let length: u64 = vec_len(&v);",
                                      "let length: u64 = proof_read_byte_count();"),
        "false-exit-contract": replace_once(source, "result == proof_read_byte_count()",
                                            "result == proof_read_count()"),
    }
    for name, variant in variants.items():
        (directory / f"negative-{name}.rb").write_text(variant, encoding="utf-8")


if __name__ == "__main__":
    main()
