"""Generate inactive near-miss source forms for a future sequence lowerer."""
from pathlib import Path
import sys


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old,new)


def main():
    directory = Path(sys.argv[1])
    output = Path(sys.argv[2])
    record = (directory/"record_samples.rb.txt").read_text(encoding="utf-8")
    scalar = (directory/"signed_scalar.rb.txt").read_text(encoding="utf-8")
    mixed = (directory/"mixed_lengths.rb.txt").read_text(encoding="utf-8")
    zero = (directory/"zero_width_value.rb.txt").read_text(encoding="utf-8")
    variants = {
        "record-incomplete-result": replace_once(record,
            "    result == new Sample<i16,const 2>{tick:7,reading:-32768,tags:[1,255]} ||\n", ""),
        "record-spare-read": replace_once(record,"    if grown {\n",
            "    if grown {\n"
            "        let inaccessible:Sample<i16,const 2> = vec_at(&samples,2);\n"),
        "record-cap-beyond-profile": replace_once(record,
            "vec_try_reserve(&mut samples,2)","vec_try_reserve(&mut samples,17)"),
        "record-moved-source": replace_once(record,
            "vec_at(&moved,0)","vec_at(&samples,0)"),
        "record-leaked-denial": replace_once(record,
            "        vec_drop(samples);\n"
            "        return new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]};",
            "        return new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]};"),
        "record-nominal-mismatch": (
            "struct Foreign<T,const N:u64> { tick:u64, reading:T, tags:[u8;N] }\n" +
            replace_once(record,
                "let first:Sample<i16,const 2> = new Sample<i16,const 2>",
                "let first:Foreign<i16,const 2> = new Foreign<i16,const 2>")),
        "record-copy-shape-mismatch": replace_once(record,
            "copied = new Sample<i16,const 2>{tick:88,reading:-1,tags:[9,9]};",
            "copied = new Sample<i16,const 3>{tick:88,reading:-1,tags:[9,9,9]};"),
        "record-incomplete-array": replace_once(record,
            "let first:Sample<i16,const 2> = new Sample<i16,const 2>{tick:7,reading:-32768,tags:[1,255]};",
            "let first:Sample<i16,const 2> = new Sample<i16,const 2>{tick:7,reading:-32768,tags:[1]};"),
        "record-unadmitted-projection": replace_once(record,
            "let saved:Sample<i16,const 2> = vec_at(&samples,0);",
            "let tick:u64 = vec_at(&samples,0).tick;\n"
            "    let saved:Sample<i16,const 2> = vec_at(&samples,0);"),
        "scalar-incomplete-result": replace_once(scalar,
            "ensures { result == -1 || result == -32768 }",
            "ensures { result == -32768 }"),
        "scalar-out-of-width": replace_once(scalar,
            "let item:i16 = -32768;","let item:i16 = -32769;"),
        "scalar-extra-contract": replace_once(scalar,
            "ensures { result == -1 || result == -32768 }",
            "ensures { result == -1 || result == -32768 }\n    ensures {true}"),
        "mixed-wrong-type-move": replace_once(mixed,
            "let moved:Vec<u16> = values;","let moved:Vec<bool> = values;"),
        "zero-width-cap-beyond-profile": replace_once(zero,
            "vec_try_reserve(&mut values,1)","vec_try_reserve(&mut values,65)"),
    }
    for name, source in variants.items():
        (output/f"negative-{name}.rb.txt").write_text(source,encoding="utf-8")
    print(f"{len(variants)} inactive negative source clients")


if __name__ == "__main__":
    main()
