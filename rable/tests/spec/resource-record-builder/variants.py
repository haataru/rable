"""Inactive near-miss drafts for the proposed ResourceProgram fixture."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    identity_body = "    return v;\n}\n\n#[verified]\nfn reserve_to"
    final_drop = "        vec_drop(peer);\n        vec_drop(current);\n        if final_len"
    variants = {
        "identity-claims-fresh": replace_once(source,
            "proof_same_owner(result, old(v))", "proof_fresh_owner(result)"),
        "identity-replaces-origin": replace_once(source, identity_body,
            "    vec_drop(v);\n    let mut fresh: Vec<u8> = vec_empty::<u8>();\n"
            "    return fresh;\n}\n\n#[verified]\nfn reserve_to"),
        "identity-lies-about-length": replace_once(source,
            "proof_len(result) == proof_len(old(v))",
            "proof_len(result) == proof_len(old(v)) + 1"),
        "reserve-failure-frame": replace_once(source,
            "ensures { result || proof_cap(v) == proof_cap(old(v)) }",
            "ensures { result || proof_cap(v) == proof_cap(old(v)) + 1 }"),
        "push-claims-full-success": replace_once(source,
            "result == (proof_len(old(v)) < proof_cap(old(v)))",
            "result == (proof_len(old(v)) <= proof_cap(old(v)))"),
        "push-wrong-byte": replace_once(source,
            "return vec_try_push(v, byte);", "return vec_try_push(v, 0);"),
        "mutate-shared": replace_once(source, "return vec_len(v);",
            "let changed: bool = vec_try_push(v, 0);\n    return vec_len(v);"),
        "consume-borrowed": replace_once(source, "return vec_try_push(v, byte);",
            "vec_drop(v);\n    return false;"),
        "index-capacity-not-length": replace_once(source,
            "requires { index < proof_len(v) }", "requires { index < proof_cap(v) }"),
        "use-moved-owner": replace_once(source,
            "let before_len: u64 = inspect_len(&current);",
            "let before_len: u64 = inspect_len(&journal);"),
        "duplicate-owner": replace_once(source,
            "let before_len: u64 = inspect_len(&current);",
            "let copied: Vec<u8> = current;\n    let before_len: u64 = inspect_len(&current);"),
        "missing-peer-drop": replace_once(source, final_drop,
            "        vec_drop(current);\n        if final_len"),
        "unsupported-capacity": replace_once(source,
            "reserve_to(&mut current, 5)", "reserve_to(&mut current, 65)"),
        "ignore-growth-denial": replace_once(source, "if grown {", "if true {"),
        "wrong-peer-frame": replace_once(source,
            "final_peer == 127", "final_peer == 126"),
        "missing-resource-effect": replace_once(source,
            "fn make_empty() -> Vec<u8> effects [Alloc]",
            "fn make_empty() -> Vec<u8>"),
    }
    for name, result in variants.items():
        (directory / f"negative-{name}.rb.txt").write_text(result, encoding="utf-8")


if __name__ == "__main__":
    main()
