"""Materialize the same source mutations exercised by the Rust proof tests."""
from pathlib import Path
import sys


def main():
    directory = Path(sys.argv[1])
    output = Path(sys.argv[2])
    current = None
    count = 0
    for line in (directory/"variants.tsv").read_text(encoding="utf-8").splitlines():
        fields = line.split("\t")
        if fields[0] == "C":
            assert current is None and len(fields) == 4
            _, name, fixture, expected = fields
            assert expected in {"typed", "return", "bounds", "profile"}
            source = (directory/f"{fixture}.rb.txt").read_text(encoding="utf-8")
            current = (name, source)
        elif fields[0] == "R":
            assert current is not None and len(fields) == 3
            name, source = current
            old, new = ("" if field == "~" else field.replace("\\n","\n") for field in fields[1:])
            assert source.count(old) == 1, (name,old)
            current = (name,source.replace(old,new))
        else:
            assert fields == ["X"] and current is not None
            name, source = current
            (output/f"negative-{name}.rb.txt").write_text(source,encoding="utf-8")
            current = None
            count += 1
    assert current is None
    print(f"{count} negative source clients")


if __name__ == "__main__":
    main()
