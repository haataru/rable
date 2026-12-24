"""Inactive near-miss drafts for one-child exclusive subslice updates."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    call = "let previous: u16 = write_be16(&mut (*r)[offset..end], high, low);"
    nested = "let previous: u16 = replace_at(&mut (*r)[lo..hi], offset, high, low);"
    pair = ("#[verified]\n#[total]\n"
            "fn pair(a: &mut [u8], b: &mut [u8]) { return; }\n\n")
    variants = {
        "false-frame": replace_once(source,
            "j == offset || j == offset + 1 || (*r)[j] == old(*r)[j]",
            "(*r)[j] == old(*r)[j]"),
        "false-old-field": replace_once(source,
            "result == cast::<u16>(old(*field)[0]) * 256 +\n                        cast::<u16>(old(*field)[1])",
            "result == cast::<u16>((*field)[0]) * 256 +\n                        cast::<u16>((*field)[1])"),
        "child-write-out-of-range": replace_once(source, "(*field)[1] = low;",
                                                   "(*field)[2] = low;"),
        "cap-is-not-parent": replace_once(source,
            "if lo > hi || hi > (*r).len() { return BAD_WINDOW; }",
            "if lo > hi || hi > 64 { return BAD_WINDOW; }"),
        "reversed-child": replace_once(source, nested,
            nested.replace("[lo..hi]", "[hi..lo]")),
        "wrong-descendant-extent": replace_once(source, call,
            call.replace("[offset..end]", "[offset + 1..end]")),
        "empty-child-write": replace_once(source,
            "ensures { (*field).len() == old(*field).len() }\n{\n    return;\n}",
            "ensures { (*field).len() == old(*field).len() }\n{\n"
            "    (*field)[0] = 0;\n    return;\n}"),
        "stored-child": replace_once(source, call,
            "let child: &mut [u8] = &mut (*r)[offset..end];\n"
            "    let previous: u16 = write_be16(child, high, low);"),
        "escaped-child": replace_once(source, call + "\n    return previous;",
                                        "return &mut (*r)[offset..end];"),
        "shared-parent": replace_once(source, "fn replace_at(r: &mut [u8],",
                                      "fn replace_at(r: &[u8],"),
        "shared-child": replace_once(source, call,
            call.replace("&mut (*r)", "&(*r)")),
        "later-parent-read": replace_once(
            replace_once(source,
                "fn stamp_single(value: u8, field: &mut [u8])",
                "fn stamp_single(field: &mut [u8], value: u8)"),
            "stamp_single((*r)[0], &mut (*r)[position..end]);",
            "stamp_single(&mut (*r)[position..end], (*r)[0]);"),
        "same-parent-disjoint": pair + replace_once(source, call,
            "pair(&mut (*r)[offset..offset + 1], &mut (*r)[offset + 1..end]);\n    " + call),
        "same-parent-empty": pair + replace_once(source, call,
            "pair(&mut (*r)[offset..offset], &mut (*r)[offset..end]);\n    " + call),
        "same-parent-forwarded": pair + replace_once(source, call,
            "pair(&mut (*r)[offset..end], r);\n    " + call),
        "signed-coordinate": replace_once(source,
            "fn copy_marker(r: &mut [u8], position: u64)",
            "fn copy_marker(r: &mut [u8], position: i64)"),
        "lost-parent-extent": replace_once(source,
            "ensures { result == old(*r).len() }", "ensures { result == 0 }"),
    }
    for name, result in variants.items():
        (directory / f"negative-{name}.rb.txt").write_text(result, encoding="utf-8")


if __name__ == "__main__":
    main()
