"""Derive exact-bound and isolated near-miss source forms."""
from pathlib import Path
import re
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    for n in (0, 3):
        # Never change the u64 type spelling or arbitrary identifier digits.
        replaced = re.sub(r"\b64\b", str(n), source)
        (directory / f"bound-{n}.rb").write_text(replaced, encoding="utf-8")

    variants = {
        "wrong-increment": replace_once(source, "attempts = attempts + 1;",
                                        "attempts = attempts + 2;"),
        "wrong-guard": replace_once(source, "while attempts < 64",
                                    "while attempts <= 64"),
        "wrong-capacity": replace_once(source, "vec_try_reserve(&mut v, 64)",
                                       "vec_try_reserve(&mut v, 63)"),
        "missing-invariant": replace_once(
            source,
            "            invariant { proof_matches_successful_reads(&v) }\n",
            "",
        ),
        "wrong-decreases": replace_once(source, "decreases { 64 - attempts }",
                                        "decreases { attempts }"),
        "wrong-byte": replace_once(source, "vec_try_push(&mut v, byte)",
                                   "vec_try_push(&mut v, 0)"),
        "extra-read": replace_once(
            source,
            "let status: u8 = io_read_byte(&mut byte);",
            "let status: u8 = io_read_byte(&mut byte);\n"
            "            let _extra: u8 = io_read_byte(&mut byte);",
        ),
        "missing-drop": replace_once(
            source, "        vec_drop(v);\n        return length;", "        return length;",
        ),
        "unsupported-totality": replace_once(source, "#[verified]", "#[verified]\n#[total]"),
        "runtime-ghost": replace_once(source, "let length: u64 = vec_len(&v);",
                                      "let length: u64 = proof_read_count();"),
        "false-exit-contract": replace_once(source, "result == proof_read_ok_count()",
                                            "result == proof_read_count()"),
    }
    for name, variant in variants.items():
        (directory / f"{name}.rb").write_text(variant, encoding="utf-8")


if __name__ == "__main__":
    main()
