"""Derive near-miss and alternate grammar cases without duplicating source."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def replace_byte(source, field, index, old, new):
    if old == new:
        return source
    if field == "good":
        buffer, prefix = "text_buffer", "t"
    else:
        buffer, prefix = "malformed_buffer", "m"
    source = replace_once(
        source,
        f"let _{field}{index}: bool = vec_try_push(&mut {buffer}, {old});",
        f"let _{field}{index}: bool = vec_try_push(&mut {buffer}, {new});",
    )
    return replace_once(
        source,
        f"let {prefix}{index}_ok: bool = {prefix}{index} == {old};",
        f"let {prefix}{index}_ok: bool = {prefix}{index} == {new};",
    )


def alternate(source, bytes_):
    original = (237, 160, 128)
    for index, (old, new) in enumerate(zip(original, bytes_, strict=True)):
        source = replace_byte(source, "bad", index, old, new)
    return source


def valid_utf8(values):
    try:
        bytes(values).decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return False
    return True


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    # Establish the expected grammar classifications using an independent
    # standard decoder before asking Rable to prove the closed branches.
    good = [65, 194, 128, 224, 160, 128, 244, 143, 191, 191]
    assert valid_utf8(good)
    assert not valid_utf8((237, 160, 128))
    alternatives = {
        "overlong": (224, 128, 128),
        "truncated": (240, 159, 152),
        "bad-continuation": (194, 65, 66),
        "isolated-continuation": (128, 65, 66),
        # U+20AC is valid: claiming this second prefix is malformed refutes.
        "valid-not-malformed": (226, 130, 172),
    }
    for name, bytes_ in alternatives.items():
        assert valid_utf8(bytes_) == (name == "valid-not-malformed")
        (directory / f"{name}.rb").write_text(alternate(source, bytes_), encoding="utf-8")

    good[2] = 65
    assert not valid_utf8(good)
    corrupt = replace_byte(source, "good", 2, 128, 65)
    (directory / "corrupt-valid.rb").write_text(corrupt, encoding="utf-8")

    wrong_owner = replace_once(
        source,
        "let malformed: bool = vec_utf8_valid(&malformed_buffer);",
        "let malformed: bool = vec_utf8_valid(&text_buffer);",
    )
    (directory / "wrong-owner.rb").write_text(wrong_owner, encoding="utf-8")

    deny = replace_once(source, "result == 42 || result == 20", "result == 42")
    (directory / "deny-is-impossible.rb").write_text(deny, encoding="utf-8")

    dropped = replace_once(
        source,
        "vec_drop(text_buffer);",
        "vec_drop(text_buffer);\n    let _after: bool = vec_utf8_valid(&text_buffer);",
    )
    (directory / "dropped-owner.rb").write_text(dropped, encoding="utf-8")


if __name__ == "__main__":
    main()
