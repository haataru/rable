"""All byte-domain results via 32 closed programs, eight exact results each.

This is generated test input only, not a proof-side table or new admission.
"""
from pathlib import Path
import subprocess
import sys


def main():
    driver, work = Path(sys.argv[1]), Path(sys.argv[2])
    for start in range(0, 256, 8):
        sample = bytes(range(start, start+8))
        expected = int.from_bytes(sample.upper(), "little")
        bindings = "\n".join(
            f"    let b{i}:u8 = uppercase_ascii({byte});" for i,byte in enumerate(sample)
        )
        # Full return bits pack each individual result, without collisions.
        terms = [f"cast::<u64>(b{i}) * {256**i}" for i in range(8)]
        expression = " + ".join(terms)
        source = work / f"case_{start}.rb"
        source.write_text(
            "mod ascii_case;\nuse crate::ascii_case::uppercase_ascii;\n"
            f"#[verified] #[total]\nfn main()->u64 ensures {{ result == {expected} }} {{\n"
            f"{bindings}\n    return {expression};\n}}\n",
            encoding="ascii",
        )
        validate = subprocess.run([driver,"validate",source],capture_output=True,text=True)
        detail = validate.stdout + validate.stderr
        assert validate.returncode == 0, (start,detail)
        assert f"bits 0x{expected:016x}" in detail, (start,detail)
        assert f"MIR and native exit agree: {expected & 255}" in detail, (start,detail)
    print("All 256 byte outputs observed exactly in 32 decoded ELF/MIR checks")


if __name__ == "__main__":
    main()
