"""Inactive near-miss drafts for the pure shared-subslice parser."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    child = "return cast::<u32>(read_be16(&(*r)[offset..end]));"
    window = "return read_at(&(*r)[lo..hi], offset);"
    variants = {
        "false-byte-order": replace_once(source,
            "ensures { result == cast::<u16>(old(*r)[0]) * 256 + cast::<u16>(old(*r)[1]) }",
            "ensures { result == cast::<u16>(old(*r)[1]) * 256 + cast::<u16>(old(*r)[0]) }"),
        "child-index-out-of-range": replace_once(source,
            "cast::<u16>((*r)[0]) * 256 + cast::<u16>((*r)[1])",
            "cast::<u16>((*r)[0]) * 256 + cast::<u16>((*r)[2])"),
        "unchecked-subtraction": replace_once(source,
            "    if offset > size { return TRUNCATED; }\n", ""),
        "unguarded-short-window": replace_once(source,
            "    if remaining < 2 { return TRUNCATED; }\n", ""),
        "wrong-field-start": replace_once(source, child,
            "return cast::<u32>(read_be16(&(*r)[offset + 1..end]));"),
        "wrong-field-end": replace_once(source,
            "let end: u64 = offset + 2;", "let end: u64 = offset + 3;"),
        "backing-cap-is-not-parent": replace_once(source,
            "if lo > hi || hi > (*r).len() { return BAD_WINDOW; }",
            "if lo > hi || hi > 64 { return BAD_WINDOW; }"),
        "reversed-window": replace_once(source, window,
            "return read_at(&(*r)[hi..lo], offset);"),
        "stored-child": replace_once(source, child,
            "let child: &[u8] = &(*r)[offset..end];\n"
            "    return cast::<u32>(read_be16(child));"),
        "mutable-child": replace_once(source, child,
            "return cast::<u32>(read_be16(&mut (*r)[offset..end]));"),
        "exclusive-parent": replace_once(source,
            "fn read_window(r: &[u8],", "fn read_window(r: &mut [u8],"),
        "signed-coordinate": replace_once(source,
            "fn read_at(r: &[u8], offset: u64)", "fn read_at(r: &[u8], offset: i64)"),
        "false-extent-contract": replace_once(source,
            "ensures { result == hi - lo }", "ensures { result == hi - lo + 1 }"),
        "overlapping-child-outside-parent": replace_once(source,
            "let last_end: u64 = lo + 3;", "let last_end: u64 = lo + 4;"),
        "wrong-relative-contract": replace_once(source,
            "result == cast::<u32>(old(*r)[lo + offset]) * 256 + cast::<u32>(old(*r)[lo + offset + 1])",
            "result == cast::<u32>(old(*r)[offset]) * 256 + cast::<u32>(old(*r)[offset + 1])"),
        "escape-child": replace_once(source, child, "return &(*r)[offset..end];"),
    }
    for name, result in variants.items():
        (directory / f"negative-{name}.rb.txt").write_text(result, encoding="utf-8")


if __name__ == "__main__":
    main()
