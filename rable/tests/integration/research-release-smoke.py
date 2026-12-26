#!/usr/bin/env python3
"""Smoke-check supplied Rable/Tessera binaries, never build or install them."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
TARGET = "x86_64-unknown-linux-gnu"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def elf_target(path):
    with path.open("rb") as stream:
        header = stream.read(64)
    if len(header) < 64 or header[:6] != b"\x7fELF\x02\x01":
        raise ValueError(f"{path.name}: expected a little-endian ELF64")
    kind, machine = struct.unpack_from("<HH", header, 16)
    if machine != 62 or kind not in (2, 3):
        raise ValueError(f"{path.name}: expected an executable x86-64 ELF")
    # ELF header establishes ISA/class, not the libc or Rust target triple.
    return {"class": "ELF64", "byte_order": "little", "machine": "x86-64",
            "type": {2: "ET_EXEC", 3: "ET_DYN"}[kind]}


def observe(cwd, args, expected):
    try:
        process = subprocess.run(
            args, cwd=cwd, capture_output=True, timeout=30, check=False,
            text=True, encoding="utf-8", errors="replace",
            env={**os.environ, "LC_ALL": "C"},
        )
        return {"argv": args, "expected_exit": expected, "exit": process.returncode,
                "stdout": process.stdout, "stderr": process.stderr,
                "passed": process.returncode == expected}
    except (OSError, subprocess.TimeoutExpired) as error:
        return {"argv": args, "expected_exit": expected,
                "exit": None, "error": str(error), "passed": False}


def require(record, condition, message):
    if not condition:
        record["passed"] = False
        record.setdefault("mismatches", []).append(message)


def verify_json(record, admitted, status):
    try:
        result = json.loads(record.get("stdout", ""))
        require(record, isinstance(result, dict)
                and result.get("schema_version") == 1
                and result.get("admitted") is admitted
                and result.get("status") == status,
                f"expected verification status {status}, admitted={admitted}")
    except ValueError:
        require(record, False, "verify did not produce a JSON document")


def verify_byte_json(record, proved):
    verify_json(record, False, "verified" if proved else "refuted")
    try:
        result = json.loads(record.get("stdout", ""))
        require(record, isinstance(result, dict)
                and result.get("profile") == "typed-pure-byte-stdio-proof-only"
                and result.get("proof_verified") is proved
                and result.get("execution_supported") is False
                and result.get("normal_paths") == (514 if proved else None),
                "expected proof-only typed byte stdio result")
    except ValueError:
        require(record, False, "typed byte verification did not produce JSON")


def observe_byte_elf(work, elf, original_digest, data, expected, output):
    record = {"argv": [f"./{elf.name}"], "stdin_hex": data.hex(),
              "expected_exit": expected, "expected_stdout_hex": output.hex(),
              "runtime_path": "", "passed": False}
    try:
        require(record, digest(elf) == original_digest, "ELF changed before invocation")
        if record.get("mismatches"):
            return record
        process = subprocess.run(record["argv"], cwd=work, input=data,
                                 capture_output=True, timeout=5, check=False,
                                 env={"PATH": "", "LC_ALL": "C"})
        record.update(exit=process.returncode, stdout_hex=process.stdout.hex(),
                      stderr_hex=process.stderr.hex(), elf_sha256=digest(elf),
                      passed=True)
        require(record, process.returncode == expected, "unexpected process exit")
        require(record, process.stdout == output, "unexpected stdout bytes")
        require(record, not process.stderr, "unexpected stderr bytes")
        require(record, record["elf_sha256"] == original_digest,
                "ELF changed after invocation")
    except (OSError, subprocess.TimeoutExpired) as error:
        record.update(error=str(error), passed=False)
    return record


def smoke_typed_byte_stdio(work, report, check):
    path = "rable/examples/pure-byte-stdio/main.rb"
    fixture = work / "pure-byte-stdio.rb"
    shutil.copy2(ROOT / path, fixture)
    report["fixtures"][fixture.name] = {"repository_path": path, "sha256": digest(fixture)}
    # Deliberately falsify exactly one existing helper body, leaving its
    # contracts and the checked I/O program unchanged.
    source = fixture.read_bytes()
    old = b"return value - 32;"
    if source.count(old) != 1:
        raise ValueError("typed byte stdio negative fixture no longer identifies one helper body")
    negative = work / "invalid-byte-stdio.rb"
    negative.write_bytes(source.replace(old, b"return value;"))
    report["fixtures"][negative.name] = {"derived_from": fixture.name,
                                          "sha256": digest(negative)}
    verify_byte_json(check(["./rable", "verify-byte-stdio", fixture.name, "--json"], 0), True)
    elf = work / "pure-byte-stdio"
    build = check(["./rable", "build-byte-stdio", fixture.name, "-o", elf.name], 0)
    require(build, "516 decoded and 516 controlled native cases" in build.get("stdout", "")
            and "512 decoded actual helper calls" in build.get("stdout", "")
            and "514 distinct modeled observations" in build.get("stdout", ""),
            "expected complete dedicated build validation")
    require(build, elf.is_file(), "expected a generated ELF")
    if build["passed"]:
        sha = digest(elf)
        report["generated_typed_byte_elf"] = {"sha256": sha, "elf": elf_target(elf)}
        # Build once. Reuse the same artifact with different input and no
        # compiler/tool lookup (PATH is empty); compare exact bytes and SHA.
        for data, expected, output in [(b"a", 0, b"A"), (b"z", 0, b"Z"), (b"", 1, b"")]:
            report["checks"].append(observe_byte_elf(work, elf, sha, data, expected, output))
    else:
        for data in [b"a", b"z", b""]:
            report["checks"].append({"argv": [f"./{elf.name}"], "stdin_hex": data.hex(),
                                     "passed": False, "skipped": "build did not validate"})
    verify_byte_json(check(["./rable", "verify-byte-stdio", negative.name, "--json"], 1), False)
    rejected = work / "rejected-byte-stdio"
    failure = check(["./rable", "build-byte-stdio", negative.name, "-o", rejected.name], 1)
    require(failure, "refuted" in failure.get("stderr", "").casefold(),
            "expected a refuted contract")
    require(failure, not os.path.lexists(rejected), "rejected proof produced an artifact")


def run_smoke(options, report):
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise ValueError("smoke requires an x86-64 Linux host (including WSL2)")
    with tempfile.TemporaryDirectory(prefix="rable-release-smoke-") as directory:
        work = Path(directory).resolve()
        if work.is_relative_to(ROOT):
            raise ValueError("temporary directory must be outside the source checkout")
        # Invoke only copies of the supplied binaries with relative input paths.
        # This current package layout needs no adjacent runtime files.
        for name, origin in [("rable", options.rable), ("tessera", options.tessera)]:
            artifact = work / name
            shutil.copy2(origin.resolve(strict=True), artifact)
            report["artifacts"][name] = {
                "sha256": digest(artifact), "bytes": artifact.stat().st_size,
            }
            report["artifacts"][name]["elf"] = elf_target(artifact)
        for path in ["rable/examples/answer.rb", "rable/examples/negative/off_by_one.rb",
                     "tessera/examples/identity.rproof", "tessera/examples/wrong_refl.rproof"]:
            source = ROOT / path
            fixture = work / source.name
            shutil.copy2(source, fixture)
            report["fixtures"][source.name] = {"repository_path": path, "sha256": digest(fixture)}

        def check(argv, exit_code):
            record = observe(work, argv, exit_code)
            report["checks"].append(record)
            return record

        verify_json(check(["./rable", "verify", "answer.rb", "--json"], 0),
                    True, "verified")
        verify_json(check(["./rable", "verify", "off_by_one.rb", "--json"], 1),
                    False, "refuted")
        build = check(["./rable", "build", "answer.rb", "-o", "answer"], 0)
        if build["passed"] and (work / "answer").is_file():
            report["generated_elf"] = {
                "sha256": digest(work / "answer"),
                "elf": elf_target(work / "answer"),
            }
            check(["./answer"], 42)
        else:
            require(build, False, "expected a generated ELF")
            report["checks"].append({"argv": ["./answer"], "passed": False,
                                     "skipped": "build did not produce an executable"})
        validation = check(["./rable", "validate", "answer.rb"], 0)
        output = validation.get("stderr", "")
        require(validation, "MIR and native exit agree: 42" in output,
                "expected native agreement on exit 42")
        require(validation, re.search(
            r"MIR and decoded ELF model agree on full return \(exit 42, [0-9]+ instructions, bits 0x000000000000002a\)",
            output) is not None, "expected decoded full return 42")
        positive = check(["./tessera", "check", "identity.rproof"], 0)
        require(positive, positive.get("stdout", "").strip() == "proved identity.rproof: identity_nat",
                "expected the identity theorem to be checked")
        negative = check(["./tessera", "check", "wrong_refl.rproof"], 1)
        require(negative, "invalid proof term" in negative.get("stderr", "")
                and not negative.get("stdout", ""), "expected rejection of the false proof term")
        if options.typed_byte_stdio:
            smoke_typed_byte_stdio(work, report, check)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rable", required=True, type=Path, help="already-built Rable executable")
    parser.add_argument("--tessera", required=True, type=Path, help="already-built standalone Tessera executable")
    parser.add_argument("--candidate-sha", required=True,
                        help="full candidate Git SHA asserted by the packager")
    parser.add_argument("--target", choices=[TARGET], default=TARGET,
                        help="packager's target triple (only x86-64 Linux supported)")
    parser.add_argument("--rable-version", required=True, help="packager's Rable version")
    parser.add_argument("--tessera-version", required=True, help="packager's Tessera version")
    parser.add_argument("--typed-byte-stdio", action="store_true",
                        help="also smoke the dedicated native typed byte stdio route")
    options = parser.parse_args()
    if not re.fullmatch(r"[a-fA-F0-9]{40}", options.candidate_sha):
        parser.error("--candidate-sha must contain exactly 40 hexadecimal digits")
    report = {
        "schema_version": 1,
        "candidate_claim": {
            "sha": options.candidate_sha.lower(), "target": options.target,
            "rable_version": options.rable_version,
            "tessera_version": options.tessera_version,
        },
        "provenance": "Candidate SHA, versions and target are packager assertions, not extracted from executables.",
        "host": {"os": platform.system(), "machine": platform.machine(),
                 "kernel": platform.release(), "python": platform.python_version()},
        "artifacts": {}, "fixtures": {}, "checks": [],
        "not_checked": ["package source correspondence", "compiler dependency versions",
                        "CI for candidate SHA", "repeatable clean builds", "full language coverage",
                        "security audit", "release approval"],
    }
    try:
        run_smoke(options, report)
    except (OSError, ValueError) as error:
        report["error"] = str(error)
    expected_checks = 14 if options.typed_byte_stdio else 7
    report["passed"] = ("error" not in report and len(report["checks"]) == expected_checks
                        and all(check["passed"] for check in report["checks"]))
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
