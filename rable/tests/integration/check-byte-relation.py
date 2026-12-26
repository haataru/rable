"""Acceptance checks use a real ordinary verifier, never a proof-side table."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(root, driver, implemented, expected, spec_fn="expected", expected_status="verified"):
    command = [
        sys.executable, root / "tools/check-byte-relation.py",
        "--rable", driver, "--implementation", implemented,
        "--implementation-function", "uppercase_ascii",
        "--specification", expected, "--specification-function", spec_fn,
    ]
    completed = subprocess.run(command, cwd=root, capture_output=True, timeout=100)
    assert completed.returncode == (0 if expected_status == "verified" else 1), completed.stderr
    report = json.loads(completed.stdout)
    assert report["status"] == expected_status, report
    assert report["relation_proved"] is (expected_status == "verified"), report
    assert report["native_admission"] is False, report
    assert report["domain"] == {"cardinality": 256, "minimum": 0, "maximum": 255, "type": "u8"}
    assert report["implementation"] == {"function": "uppercase_ascii", "sha256": sha(implemented)}
    assert report["specification"] == {"function": spec_fn, "sha256": sha(expected)}
    assert report["compiler_sha256"] == sha(driver)
    return report


def main():
    root = Path(__file__).resolve().parents[2]
    driver = Path(sys.argv[1]).resolve(strict=True)
    impl = root / "library/ascii_case.rb"
    spec = root / "examples/byte-relation/specification.rb"
    positive = run(root, driver, impl, spec)
    assert set(positive["stages"]) == {"implementation", "specification", "relation"}
    findings = positive["stages"]["relation"]["report"]["findings"]
    assert {f["function"] for f in findings} == {
        "relation", "__rable_module_14_implementation_15_uppercase_ascii",
        "__rable_module_13_specification_8_expected",
    }
    assert all(f["status"] == "proved" for f in findings)
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        wrong = work / "wrong.rb"
        wrong.write_text(
            "#[verified] #[total]\n"
            "pub fn expected(x:u8)->u8 ensures{result==x} {return x;}\n"
        )
        negative = run(root, driver, impl, wrong, expected_status="refuted")
        assert negative["stages"]["implementation"]["status"] == "verified"
        assert negative["stages"]["specification"]["status"] == "verified"
        failure = negative["stages"]["relation"]["report"]["findings"]
        assert any(f["function"] == "relation" and f["status"] == "refuted"
                   and f["counterexample"] for f in failure), failure

        weak = work / "weak.rb"
        weak.write_text(
            "#[verified] #[total]\n"
            "pub fn expected(x:u8)->u8 ensures{true} {"
            "if x>=97 && x<=122{return x-32;} return x;}\n"
        )
        inconclusive = run(root, driver, impl, weak, expected_status="unknown")
        assert inconclusive["stages"]["specification"]["status"] == "verified"
        assert inconclusive["stages"]["relation"]["status"] == "unknown"

        partial = work / "partial.rb"
        partial.write_text(
            "#[verified] #[total]\n"
            "pub fn expected(x:u8)->u8 requires{x<97} ensures{result==x} {return x;}\n"
        )
        partial_error = run(root, driver, impl, partial, expected_status="refuted")
        assert partial_error["stages"]["specification"]["status"] == "verified"
        assert any("requires" in f["obligation"] and f["status"] == "refuted"
                   for f in partial_error["stages"]["relation"]["report"]["findings"])
        wrong_type = work / "wrong_type.rb"
        wrong_type.write_text(
            "#[verified] #[total]\n"
            "pub fn expected(x:u16)->u16 ensures{result==x} {return x;}\n"
        )
        invalid = run(root, driver, impl, wrong_type, expected_status="error")
        assert invalid["stages"]["specification"]["status"] == "verified"

        private = work / "private.rb"
        private.write_text(
            "#[verified] #[total]\n"
            "fn expected(x:u8)->u8 ensures{result==x} {return x;}\n"
        )
        private_error = run(root, driver, impl, private, expected_status="error")
        assert private_error["stages"]["specification"]["status"] == "verified"

        dependent = work / "dependent.rb"
        dependent.write_text(
            "mod implementation;\n"
            "#[verified] #[total]\n"
            "pub fn expected(x:u8)->u8 {return implementation::uppercase_ascii(x);}\n"
        )
        isolated_error = run(root, driver, impl, dependent, expected_status="error")
        assert isolated_error["stages"]["specification"]["status"] == "error"
        assert "relation" not in isolated_error["stages"]

        malformed = subprocess.run(
            [sys.executable, root / "tools/check-byte-relation.py",
             "--rable", driver, "--implementation", impl,
             "--implementation-function", "x;bad",
             "--specification", spec, "--specification-function", "expected"],
            cwd=root, capture_output=True, timeout=10,
        )
        assert malformed.returncode == 2 and not malformed.stdout

    print("Ordinary byte-relation statuses: verified, refuted, unknown, and error")


if __name__ == "__main__":
    main()
