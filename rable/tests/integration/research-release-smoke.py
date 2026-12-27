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


def observe(cwd, args, expected, timeout=30):
    try:
        process = subprocess.run(
            args, cwd=cwd, capture_output=True, timeout=timeout, check=False,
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


def observe_line_report_elf(work, elf, original_digest, data, expected, output,
                            consumed, *, write_error=False, read_error=False):
    record = {"argv": [f"./{elf.name}"], "stdin_hex": data.hex(),
              "expected_exit": expected, "expected_stdout_hex": output.hex(),
              "expected_consumed": consumed, "initial_write_error": write_error,
              "runtime_path": "", "passed": False}
    if read_error:
        record["initial_read_error"] = True
        if data:
            raise ValueError("initial read-error fixture must have empty input")
    try:
        require(record, digest(elf) == original_digest, "ELF changed before invocation")
        if record.get("mismatches"):
            return record
        # A private seekable input exposes the actual consumed offset, not
        # just observed stdout. A read-only stdout controls an initial error.
        with tempfile.TemporaryDirectory(prefix="line-report-", dir=work) as directory:
            input_path = Path(directory) / "input"
            output_path = Path(directory) / "output"
            input_path.write_bytes(data)
            output_path.write_bytes(b"")
            with input_path.open("wb" if read_error else "rb") as inp, output_path.open("rb" if write_error else "wb") as out:
                process = subprocess.run(record["argv"], cwd=work, stdin=inp, stdout=out,
                                         stderr=subprocess.PIPE, timeout=5, check=False,
                                         env={"PATH": "", "LC_ALL": "C"})
                actual_consumed = inp.tell()
            actual_output = output_path.read_bytes()
        record.update(exit=process.returncode, stdout_hex=actual_output.hex(),
                      stderr_hex=process.stderr.hex(), consumed=actual_consumed,
                      elf_sha256=digest(elf), passed=True)
        require(record, process.returncode == expected, "unexpected process exit")
        require(record, actual_output == output, "unexpected stdout bytes")
        require(record, actual_consumed == consumed, "unexpected consumed input offset")
        require(record, not process.stderr, "unexpected stderr bytes")
        require(record, record["elf_sha256"] == original_digest,
                "ELF changed after invocation")
    except (OSError, subprocess.TimeoutExpired) as error:
        record.update(error=str(error), passed=False)
    return record


def smoke_line_report(work, report, check):
    path = "rable/examples/line-report/raw_echo.rb"
    fixture = work / "raw-echo.rb"
    shutil.copy2(ROOT / path, fixture)
    report["fixtures"][fixture.name] = {"repository_path": path, "sha256": digest(fixture)}
    # Strengthen only the returned status contract; LF is not the only
    # possible completed input. The existing source and runtime stay intact.
    source = fixture.read_bytes()
    old = b"ensures { result.status <= 4 }"
    if source.count(old) != 1:
        raise ValueError("line-report negative fixture no longer identifies one status contract")
    negative = work / "invalid-line-report.rb"
    negative.write_bytes(source.replace(old, b"ensures { result.status == 0 }"))
    report["fixtures"][negative.name] = {"derived_from": fixture.name,
                                          "sha256": digest(negative)}
    proof = check(["./rable", "verify-line-output", fixture.name], 0)
    require(proof, "proved pure line output continuation and typed extent" in proof.get("stdout", "")
            and "No actual stdout or executable admission." in proof.get("stdout", ""),
            "expected the proof-only line-output result")
    elf = work / "raw-echo"
    # The public build validates the complete fixed corpus before publishing.
    # Use the same bounded wall-clock timeout as the public entry test, not a
    # different proof budget or a skipped runtime validation stage.
    build = check(["./rable", "build-line-report", fixture.name, "-o", elf.name], 0, timeout=1200)
    summary = build.get("stdout", "")
    require(build, "1863 decoded completed reports" in summary
            and "1838 controlled native completed reports" in summary
            and "25 prefix read-error cases model-only" in summary,
            "expected complete dedicated build validation")
    for label in ("modeled write failures", "modeled incomplete write schedules",
                  "decoded actual helper calls", "controlled initial write errors"):
        match = re.search(r"(\d+) " + label, summary)
        require(build, match is not None and int(match.group(1)) > 0,
                f"expected positive count of {label}")
    require(build, elf.is_file(), "expected a generated ELF")
    # Two packed words, including NUL and high-bit bytes; no LF in the payload.
    full = bytes((0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 252, 253, 254, 255))
    cases = [
        (b"hello\nrest", 0, b"hello", 6, False),
        (b"abc", 1, b"abc", 3, False),
        (b"", 2, b"", 0, False),
        (full + b"\nrest", 0, full, 17, False),
        (full + b"Xrest", 3, full, 17, False),
        (b"abc\nrest", 255, b"", 4, True),
    ]
    if build["passed"]:
        sha = digest(elf)
        metadata = elf_target(elf)
        report["generated_line_report_elf"] = {"sha256": sha, "elf": metadata}
        require(build, metadata["type"] == "ET_EXEC", "expected the non-PIE line-report executable")
        for data, expected, output, consumed, write_error in cases:
            report["checks"].append(observe_line_report_elf(
                work, elf, sha, data, expected, output, consumed, write_error=write_error))
        duplicate = check(["./rable", "build-line-report", fixture.name, "-o", elf.name], 1)
        duplicate["elf_sha256"] = digest(elf)
        require(duplicate, "output already exists" in duplicate.get("stderr", "")
                and not duplicate.get("stdout", "") and duplicate["elf_sha256"] == sha,
                "existing ELF was not rejected unchanged")
    else:
        for data, *_ in cases:
            report["checks"].append({"argv": [f"./{elf.name}"], "stdin_hex": data.hex(),
                                     "passed": False, "skipped": "build did not validate"})
        report["checks"].append({"argv": ["./rable", "build-line-report", fixture.name, "-o", elf.name],
                                 "passed": False, "skipped": "build did not validate"})
    failure = check(["./rable", "verify-line-output", negative.name], 1)
    require(failure, "refuted" in failure.get("stderr", "").casefold() and not failure.get("stdout", ""),
            "expected a refuted status contract")
    rejected = work / "rejected-line-report"
    failure = check(["./rable", "build-line-report", negative.name, "-o", rejected.name], 1)
    require(failure, "refuted" in failure.get("stderr", "").casefold() and not failure.get("stdout", ""),
            "expected a refuted status contract")
    require(failure, not os.path.lexists(rejected), "rejected proof produced an artifact")


def smoke_stream_report(work, report, check):
    # Copy the ordinary two-module source project, never rely on imports
    # being resolved back into the checkout. The program itself is Rable.
    project = work / "stream-report"
    project.mkdir()
    for name in ("main.rb", "support.rb"):
        path = f"rable/examples/stream-report/{name}"
        fixture = project / name
        shutil.copy2(ROOT / path, fixture)
        report["fixtures"][f"stream-report/{name}"] = {
            "repository_path": path, "sha256": digest(fixture),
        }
    source = (project / "main.rb").read_bytes()
    old = b"ensures { result.count == 0 }"
    if source.count(old) != 1:
        raise ValueError("stream-report negative fixture no longer identifies one initializer contract")
    negative = project / "invalid.rb"
    negative.write_bytes(source.replace(old, b"ensures { result.count == 255 }"))
    report["fixtures"]["stream-report/invalid.rb"] = {
        "derived_from": "stream-report/main.rb", "sha256": digest(negative),
    }
    fixture_name = "stream-report/main.rb"
    proof = check(["./rable", "verify-stream-transition", fixture_name], 0)
    require(proof, "proved stream initialization, inductive transition and output extent" in proof.get("stdout", "")
            and "No host I/O or executable admission." in proof.get("stdout", ""),
            "expected proof-only stream transition result")
    elf = work / "raw-stream"
    command = ["./rable", "build-stream-report", fixture_name, "-o", elf.name]
    if proof["passed"]:
        build = check(command, 0, timeout=1800)
    else:
        build = {"argv": command, "passed": False, "skipped": "stream transition proof did not validate"}
        report["checks"].append(build)
    summary = build.get("stdout", "")
    match = re.search(
        r"(\d+) decoded completed streams, (\d+) modeled write failures, "
        r"(\d+) modeled incomplete schedules; (\d+) controlled native completed streams, "
        r"(\d+) controlled initial read errors, (\d+) controlled initial write errors; "
        r"(\d+) model-only completed cases", summary)
    require(build, match is not None, "expected dedicated bounded stream validation counts")
    if match is not None:
        completed, failures, incomplete, native, read_errors, write_errors, model_only = (
            int(value) for value in match.groups())
        physical = native + read_errors + write_errors
        require(build, min(completed, failures, incomplete, native, read_errors, write_errors, model_only) > 0
                and physical <= 12 and model_only == completed + failures - physical,
                "expected complete, bounded source-derived validation partition")
    require(build, "At most 32 line attempts, 16 stored input bytes and 16 output bytes per line" in summary
            and "0 empty EOF, 1 partial EOF, 2 overflow, 3 read error, 4 application stop, 5 line limit, 6 write failure" in summary
            and "Source status is internal data." in summary and "Finite translation validation only" in summary,
            "expected exact bounded profile and distinct terminal status")
    require(build, elf.is_file(), "expected a generated ELF")
    full = bytes((0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 252, 253, 254, 255))
    # Literal independent outputs, consumed positions and process stops.
    # In particular the source step's status255 must not be a process exit.
    cases = [
        (b"abc\nDEF\n", 0, b"abcDEF", 8, False, False),
        (b"", 0, b"", 0, False, False),
        (b"\n" + full + b"\nA", 1, full + b"A", 19, False, False),
        (b"X\nY\n", 4, b"X", 2, False, False),
        (full + b"Xnext\n", 2, full, 17, False, False),
        (b"A\n" * 32 + b"Z\n", 5, b"A" * 32, 64, False, False),
        (b"", 3, b"", 0, False, True),
        (b"\n" + full + b"\nnext\n", 6, b"", 18, True, False),
    ]
    if build["passed"]:
        sha = digest(elf)
        metadata = elf_target(elf)
        report["generated_stream_report_elf"] = {"sha256": sha, "elf": metadata}
        require(build, metadata["type"] == "ET_EXEC", "expected the non-PIE stream-report executable")
        if build["passed"]:
            for data, expected, output, consumed, write_error, read_error in cases:
                report["checks"].append(observe_line_report_elf(
                    work, elf, sha, data, expected, output, consumed,
                    write_error=write_error, read_error=read_error))
            duplicate = check(["./rable", "build-stream-report", fixture_name, "-o", elf.name], 1)
            duplicate["elf_sha256"] = digest(elf)
            require(duplicate, "output already exists" in duplicate.get("stderr", "")
                    and not duplicate.get("stdout", "") and duplicate["elf_sha256"] == sha,
                    "existing ELF was not rejected unchanged")
    if not build["passed"]:
        for data, *_ in cases:
            report["checks"].append({"argv": [f"./{elf.name}"], "stdin_hex": data.hex(),
                                     "passed": False, "skipped": "build did not validate"})
        report["checks"].append({"argv": ["./rable", "build-stream-report", fixture_name, "-o", elf.name],
                                 "passed": False, "skipped": "build did not validate"})
    failure = check(["./rable", "verify-stream-transition", "stream-report/invalid.rb"], 1)
    require(failure, "refuted" in failure.get("stderr", "").casefold() and not failure.get("stdout", ""),
            "expected a concretely refuted initializer contract")
    rejected = work / "rejected-stream-report"
    failure = check(["./rable", "build-stream-report", "stream-report/invalid.rb", "-o", rejected.name], 1)
    require(failure, "refuted" in failure.get("stderr", "").casefold() and not failure.get("stdout", ""),
            "expected a concretely refuted initializer contract")
    require(failure, not os.path.lexists(rejected), "rejected proof produced an artifact")


def verify_resource_json(record, proved):
    # Even successful resource verification is proof-only. An unsuccessful
    # candidate is reported as unknown, not as a replayed counterexample.
    verify_json(record, False, "verified" if proved else "unknown")
    try:
        result = json.loads(record.get("stdout", ""))
        require(record, isinstance(result, dict)
                and result.get("profile") == "compositional-resource-proof-only"
                and result.get("proof_verified") is proved
                and result.get("execution_supported") is False,
                "expected proof-only resource program verification")
    except ValueError:
        require(record, False, "resource verification did not produce JSON")


def smoke_resource_profile(work, report, check):
    # Only these fixed benign standalone sources are copied from the exact
    # candidate into the outside-checkout smoke directory. The supplied
    # compiler builds each once; no checkout runtime or generated source is
    # used by the resulting program.
    fixtures = [
        ("rable/examples/closed-resource/fresh-reader.rb", "fresh-reader", 1,
         [17, 173], 173, (20, 2, 2, 2)),
        ("rable/examples/closed-resource/moved-owners.rb", "moved-owners", 2,
         [21, 22, 255], 255, (41, 6, 8, 0)),
    ]
    generated = {}
    report["generated_resource_profile_elfs"] = generated
    for repository_path, name, width, codes, expected, totals in fixtures:
        fixture = work / f"{name}.rb"
        shutil.copy2(ROOT / repository_path, fixture)
        report["fixtures"][fixture.name] = {
            "repository_path": repository_path, "sha256": digest(fixture),
        }
        proof = check(["./rable", "verify-resource", fixture.name, "--json"], 0)
        verify_resource_json(proof, True)
        elf = work / name
        command = ["./rable", "build", fixture.name, "--profile", "resource", "-o", elf.name]
        if proof["passed"]:
            build = check(command, 0, timeout=180)
        else:
            build = {"argv": command, "passed": False, "skipped": "resource proof did not validate"}
            report["checks"].append(build)
        summary = build.get("stdout", "")
        # Counts and source statuses are independent literals, not inferred
        # from a process exit or from the compiler's own reported values.
        require(build, f"resource profile; {1 << width} modeled allocation histories "
                f"(maximum {width} positive reserve sites), modeled exit statuses {codes}; "
                f"modeled all-available exit {expected}" in summary
                and "no generated process during compilation" in summary,
                "expected complete resource-history count, source outcomes and modeled exit")
        events, responses, retired, accepted = totals
        require(build, f"{events} modeled events, {responses} allocation responses, "
                f"{retired} retired owners, {accepted} accepted owner returns." in summary
                and "not a physical heap trace" in summary,
                "expected exact literal resource event totals and evidence scope")
        require(build, elf.is_file() and not elf.is_symlink() and (elf.stat().st_mode & 0o111) != 0,
                "expected a regular executable resource ELF")
        if build["passed"]:
            sha = digest(elf)
            metadata = elf_target(elf)
            generated[name] = {"sha256": sha, "bytes": elf.stat().st_size, "elf": metadata}
            require(build, metadata["type"] == "ET_EXEC", "expected the non-PIE resource executable")
        if build["passed"]:
            # This additional user-facing observation does not infer a
            # physical allocation path. The source has no I/O operations;
            # use exactly the built artifact with unused seekable stdin,
            # empty PATH, empty output, fixed deadline and unchanged SHA.
            report["checks"].append(observe_line_report_elf(
                work, elf, sha, b"unused release resource input", expected, b"", 0))
            duplicate = check(command, 1)
            duplicate["elf_sha256"] = digest(elf) if elf.is_file() and not elf.is_symlink() else None
            require(duplicate, "output already exists" in duplicate.get("stderr", "")
                    and not duplicate.get("stdout", "") and duplicate["elf_sha256"] == sha,
                    "existing resource ELF was not rejected unchanged")
        else:
            report["checks"].append({"argv": [f"./{elf.name}"], "passed": False,
                                     "skipped": "resource build did not validate"})
            report["checks"].append({"argv": command, "passed": False,
                                     "skipped": "resource build did not validate"})

    valid = work / "fresh-reader.rb"
    negative = work / "false-resource-contract.rb"
    source = valid.read_bytes()
    old = b"ensures{result==17 || result==173}"
    if source.count(old) != 1:
        raise ValueError("resource negative fixture no longer identifies one result contract")
    negative.write_bytes(source.replace(old, b"ensures{result==1}"))
    report["fixtures"][negative.name] = {"derived_from": valid.name, "sha256": digest(negative)}
    verify_resource_json(check(["./rable", "verify-resource", negative.name, "--json"], 1), False)
    rejected = work / "rejected-resource-proof"
    failure = check(["./rable", "build", negative.name, "--profile", "resource", "-o", rejected.name], 1)
    require(failure, "resource proof unknown" in failure.get("stderr", "")
            and not failure.get("stdout", "") and not os.path.lexists(rejected),
            "unknown resource proof must not publish or fall back")

    path = "rable/tests/spec/resource-build-profile/four-growth-sites.rb"
    overbound = work / "four-growth-sites.rb"
    shutil.copy2(ROOT / path, overbound)
    report["fixtures"][overbound.name] = {"repository_path": path, "sha256": digest(overbound)}
    # A complete source proof is explicitly not executable admission.
    verify_resource_json(check(["./rable", "verify-resource", overbound.name, "--json"], 0), True)
    rejected = work / "rejected-resource-bound"
    failure = check(["./rable", "build", overbound.name, "--profile", "resource", "-o", rejected.name], 1)
    require(failure, "closed resource graph admission" in failure.get("stderr", "")
            and "ReservationBound" in failure.get("stderr", "")
            and not failure.get("stdout", "") and not os.path.lexists(rejected),
            "proof-only four-site graph must not publish or fall back")

    dangling = work / "dangling-resource"
    target = "unused-resource-destination"
    dangling.symlink_to(target)
    failure = check(["./rable", "build", valid.name, "--profile", "resource", "-o", dangling.name], 1)
    require(failure, "output already exists" in failure.get("stderr", "")
            and not failure.get("stdout", "") and dangling.is_symlink()
            and os.readlink(dangling) == target and not os.path.lexists(work / target),
            "dangling resource output was not rejected unchanged")


def verify_typed_sequence_json(record, proved):
    # This profile is the closed-main Copy sequence proof, not successful
    # native admission. Negative contracts must actually be refuted.
    verify_json(record, False, "verified" if proved else "refuted")
    try:
        result = json.loads(record.get("stdout", ""))
        require(record, isinstance(result, dict)
                and result.get("profile") == "closed-copy-call-sequence-proof-only"
                and result.get("proof_scope") == "closed-main-reachable-calls"
                and result.get("proof_verified") is proved
                and result.get("execution_supported") is False,
                "expected closed-main proof-only typed sequence verification")
        if isinstance(result, dict) and proved:
            require(record, result.get("declaration_count") == 1
                    and result.get("reachable_function_count") == 1
                    and result.get("unreached_function_count") == 0
                    and result.get("modeled_owner_call_events") == 0
                    and result.get("modeled_owner_return_events") == 0,
                    "expected one reached closed main, no owner-bearing calls/returns")
    except ValueError:
        require(record, False, "typed sequence verification did not produce JSON")


def smoke_typed_sequence_profile(work, report, check):
    # Exact fixed source fixtures from the typed profile CLI acceptance.
    # A release observation additionally invokes the published ELF itself,
    # outside the checkout; no arbitrary source/path or FFI is supplied.
    fixtures = [
        ("signed-scalar", 4, 2, 73),
        ("distinct-records", 4, 2, 149),
        ("zero-growth", 1, 0, 157),
    ]
    generated = {}
    report["generated_typed_sequence_profile_elfs"] = generated
    for name, histories, growth, expected in fixtures:
        repository_path = f"rable/examples/closed-typed-sequence/{name}.rb"
        fixture = work / f"{name}.rb"
        shutil.copy2(ROOT / repository_path, fixture)
        report["fixtures"][fixture.name] = {
            "repository_path": repository_path, "sha256": digest(fixture),
        }
        proof = check(["./rable", "verify-sequence-module", fixture.name, "--json"], 0)
        verify_typed_sequence_json(proof, True)
        elf = work / name
        command = ["./rable", "build", fixture.name, "--profile", "typed-sequence", "-o", elf.name]
        if proof["passed"]:
            build = check(command, 0, timeout=180)
        else:
            build = {"argv": command, "passed": False, "skipped": "sequence proof did not validate"}
            report["checks"].append(build)
        # Expected histories, consumed growth bound and ordinary source
        # result are independent fixture literals. Do not treat physical
        # status as evidence of which allocation history actually occurred.
        summary = (
            f"built {elf.name}: typed-sequence profile; {histories} modeled allocation histories "
            f"(maximum {growth} positive growth responses); controlled ordinary native exit {expected}\n"
            "Bounded standalone typed sequence validation only; the native run observes exit status "
            "and descriptors, not a physical heap trace."
        )
        require(build, build.get("stdout", "").strip() == summary and not build.get("stderr", ""),
                "expected exact complete typed sequence build report and evidence scope")
        require(build, elf.is_file() and not elf.is_symlink() and (elf.stat().st_mode & 0o111) != 0,
                "expected a regular executable typed sequence ELF")
        if build["passed"]:
            sha = digest(elf)
            metadata = elf_target(elf)
            generated[name] = {"sha256": sha, "bytes": elf.stat().st_size, "elf": metadata}
            require(build, metadata["type"] == "ET_EXEC", "expected the non-PIE typed sequence executable")
        if build["passed"]:
            report["checks"].append(observe_line_report_elf(
                work, elf, sha, b"unused release typed-sequence input", expected, b"", 0))
            duplicate = check(command, 1)
            duplicate["elf_sha256"] = digest(elf) if elf.is_file() and not elf.is_symlink() else None
            require(duplicate, "output already exists" in duplicate.get("stderr", "")
                    and not duplicate.get("stdout", "") and duplicate["elf_sha256"] == sha,
                    "existing typed sequence ELF was not rejected unchanged")
        else:
            report["checks"].append({"argv": [f"./{elf.name}"], "passed": False,
                                     "skipped": "typed sequence build did not validate"})
            report["checks"].append({"argv": command, "passed": False,
                                     "skipped": "typed sequence build did not validate"})

    valid = work / "signed-scalar.rb"
    negative = work / "false-typed-sequence-contract.rb"
    source = valid.read_bytes()
    old = b"ensures{result==13 || result==29 || result==73}"
    if source.count(old) != 1:
        raise ValueError("typed sequence negative fixture no longer identifies one result contract")
    negative.write_bytes(source.replace(old, b"ensures{result==1}"))
    report["fixtures"][negative.name] = {"derived_from": valid.name, "sha256": digest(negative)}
    verify_typed_sequence_json(
        check(["./rable", "verify-sequence-module", negative.name, "--json"], 1), False)
    rejected = work / "rejected-typed-sequence-proof"
    failure = check(["./rable", "build", negative.name, "--profile", "typed-sequence",
                     "-o", rejected.name], 1)
    require(failure, "refuted" in failure.get("stderr", "").casefold()
            and not failure.get("stdout", "") and not os.path.lexists(rejected),
            "refuted typed sequence proof must not publish or fall back")

    outside = [
        ("too-wide", "OutsideByteProfile"),
        ("four-growth", "IncompleteSchedule"),
        ("zero-width", "UnsupportedShape"),
    ]
    for name, diagnostic in outside:
        path = f"rable/tests/spec/typed-sequence-build-profile/{name}.rb"
        overbound = work / f"{name}.rb"
        shutil.copy2(ROOT / path, overbound)
        report["fixtures"][overbound.name] = {"repository_path": path, "sha256": digest(overbound)}
        # A proved source beyond the compiled capacity/response/shape bound
        # still cannot be used to manufacture a native artifact.
        verify_typed_sequence_json(
            check(["./rable", "verify-sequence-module", overbound.name, "--json"], 0), True)
        rejected = work / f"rejected-typed-sequence-{name}"
        failure = check(["./rable", "build", overbound.name, "--profile", "typed-sequence",
                         "-o", rejected.name], 1)
        require(failure, "typed-sequence " in failure.get("stderr", "")
                and diagnostic in failure.get("stderr", "")
                and not failure.get("stdout", "") and not os.path.lexists(rejected),
                f"proof-only {name} case must not publish or fall back")

    # The distinct nominal Copy records must not leak into other build
    # routes, and flags cannot select this route ambiguously.
    nominal = work / "distinct-records.rb"
    for label, flags in [("default", []), ("resource", ["--profile", "resource"])]:
        rejected = work / f"typed-sequence-wrong-{label}"
        failure = check(["./rable", "build", nominal.name, *flags, "-o", rejected.name], 1)
        require(failure, bool(failure.get("stderr", "")) and not failure.get("stdout", "")
                and not os.path.lexists(rejected), "wrong build route must reject without artifact")

    # Fresh fixture name for omitted -o: its implicit default output cannot
    # coincide with an already built specimen and hide an accidental write.
    flag_source = work / "typed-sequence-flags.rb"
    shutil.copy2(valid, flag_source)
    report["fixtures"][flag_source.name] = {"derived_from": valid.name, "sha256": digest(flag_source)}
    default_output = flag_source.with_suffix("")
    ambiguous = work / "typed-sequence-ambiguous-output"
    for args in [
        ["--profile", "typed-sequence"],
        ["--profile", "typed-sequence", "--profile", "resource", "-o", ambiguous.name],
    ]:
        failure = check(["./rable", "build", flag_source.name, *args], 2)
        require(failure, bool(failure.get("stderr", "")) and not failure.get("stdout", "")
                and not os.path.lexists(default_output) and not os.path.lexists(ambiguous),
                "invalid typed sequence profile flags must fail without any artifact")

    dangling = work / "dangling-typed-sequence"
    target = "unused-typed-sequence-destination"
    dangling.symlink_to(target)
    failure = check(["./rable", "build", valid.name, "--profile", "typed-sequence", "-o", dangling.name], 1)
    require(failure, "output already exists" in failure.get("stderr", "")
            and not failure.get("stdout", "") and dangling.is_symlink()
            and os.readlink(dangling) == target and not os.path.lexists(work / target),
            "dangling typed sequence output was not rejected unchanged")


def verify_owner_sequence_json(record, profile, proved, *, declarations=None,
                               returns=None, owner_calls=None, owner_returns=None, normal_paths=3):
    verify_json(record, False, "verified" if proved else "refuted")
    try:
        result = json.loads(record.get("stdout", ""))
        require(record, isinstance(result, dict)
                and result.get("profile") == profile
                and result.get("proof_scope") == "closed-main-reachable-calls"
                and result.get("proof_verified") is proved
                and result.get("execution_supported") is False,
                "expected closed-main proof-only owner sequence verification")
        if isinstance(result, dict) and proved:
            require(record, result.get("declaration_count") == declarations
                    and result.get("reachable_function_count") == declarations
                    and result.get("unreached_function_count") == 0
                    and result.get("normal_paths") == normal_paths
                    and result.get("observed_return_count") == returns
                    and result.get("modeled_owner_call_events") == owner_calls
                    and result.get("modeled_owner_return_events") == owner_returns,
                    "expected precise reachable owner call/return and modeled path counts")
        elif isinstance(result, dict):
            require(record, result.get("normal_paths") is None
                    and result.get("modeled_owner_call_events") is None,
                    "refuted proof must not report completed histories")
    except ValueError:
        require(record, False, "owner sequence verification did not produce JSON")


def smoke_composed_typed_sequence_profile(work, report, check):
    # Fixed independent expected source outcomes. Three distinct completed
    # modeled paths (initial denial or two possible later growth outcomes)
    # are not the same count as the four full supplied response histories.
    profile = "closed-owner-transfer-sequence-proof-only"
    generated = {}
    report["generated_composed_typed_sequence_profile_elfs"] = generated
    for name, declarations, owner_events, status in [
        ("take-return", 2, 2, 173), ("fresh-owner", 3, 5, 181),
    ]:
        path = f"rable/examples/closed-typed-sequence/{name}.rb"
        fixture = work / f"{name}.rb"
        shutil.copy2(ROOT / path, fixture)
        source_sha = digest(fixture)
        report["fixtures"][fixture.name] = {"repository_path": path, "sha256": source_sha}
        proof = check(["./rable", "verify-sequence-module", fixture.name, "--json"], 0)
        verify_owner_sequence_json(proof, profile, True, declarations=declarations,
                                   returns=2, owner_calls=owner_events, owner_returns=owner_events)
        elf = work / name
        command = ["./rable", "build", fixture.name, "--profile", "typed-sequence", "-o", elf.name]
        if proof["passed"]:
            build = check(command, 0, timeout=180)
        else:
            build = {"argv": command, "passed": False, "skipped": "sequence proof did not validate"}
            report["checks"].append(build)
        summary = (
            f"built {elf.name}: typed-sequence profile; 4 modeled allocation histories "
            f"(maximum 2 positive growth responses); controlled ordinary native exit {status}\n"
            "Bounded standalone typed sequence validation only; the native run observes exit status "
            "and descriptors, not a physical heap trace."
        )
        require(build, build.get("stdout", "").strip() == summary and not build.get("stderr", ""),
                "expected exact composed typed sequence build report and evidence scope")
        require(build, elf.is_file() and not elf.is_symlink() and (elf.stat().st_mode & 0o7777) == 0o500,
                "expected a regular mode-0500 composed typed sequence ELF")
        require(build, digest(fixture) == source_sha, "source changed during build")
        if build["passed"]:
            sha = digest(elf)
            metadata = elf_target(elf)
            generated[name] = {"sha256": sha, "bytes": elf.stat().st_size, "elf": metadata}
            require(build, metadata["type"] == "ET_EXEC", "expected a non-PIE executable")
        if build["passed"]:
            report["checks"].append(observe_line_report_elf(
                work, elf, sha, b"unused composed sequence input", status, b"", 0))
            duplicate = check(command, 1)
            duplicate["elf_sha256"] = digest(elf) if elf.is_file() and not elf.is_symlink() else None
            require(duplicate, "output already exists" in duplicate.get("stderr", "")
                    and not duplicate.get("stdout", "") and duplicate["elf_sha256"] == sha,
                    "existing composed typed sequence ELF was not rejected unchanged")
        else:
            report["checks"].append({"argv": [f"./{elf.name}"], "passed": False,
                                     "skipped": "composed typed sequence build did not validate"})
            report["checks"].append({"argv": command, "passed": False,
                                     "skipped": "composed typed sequence build did not validate"})

    valid = work / "fresh-owner.rb"
    negative = work / "false-composed-typed-sequence-contract.rb"
    source = valid.read_bytes()
    old = b"ensures{result==17 || result==181}"
    if source.count(old) != 1:
        raise ValueError("composed sequence negative no longer identifies one result contract")
    negative.write_bytes(source.replace(old, b"ensures{result==1}"))
    report["fixtures"][negative.name] = {"derived_from": valid.name, "sha256": digest(negative)}
    verify_owner_sequence_json(
        check(["./rable", "verify-sequence-module", negative.name, "--json"], 1), profile, False)
    rejected = work / "rejected-composed-sequence-proof"
    failure = check(["./rable", "build", negative.name, "--profile", "typed-sequence", "-o", rejected.name], 1)
    require(failure, "refuted" in failure.get("stderr", "").casefold()
            and not failure.get("stdout", "") and not os.path.lexists(rejected),
            "refuted composed sequence proof must not publish or fall back")

    valid = work / "take-return.rb"
    outside = work / "composed-sequence-outside-bound.rb"
    source = valid.read_bytes()
    changes = [(b"proof_cap(result)==2", b"proof_cap(result)==17"),
               (b"vec_try_reserve(&mut buffer,2)", b"vec_try_reserve(&mut buffer,17)")]
    for old, new in changes:
        if source.count(old) != 1:
            raise ValueError("composed sequence outside-bound fixture no longer identifies one reserve")
        source = source.replace(old, new)
    outside.write_bytes(source)
    report["fixtures"][outside.name] = {"derived_from": valid.name, "sha256": digest(outside)}
    verify_owner_sequence_json(
        check(["./rable", "verify-sequence-module", outside.name, "--json"], 0),
        profile, True, declarations=2, returns=2, owner_calls=2, owner_returns=2)
    rejected = work / "rejected-composed-sequence-bound"
    failure = check(["./rable", "build", outside.name, "--profile", "typed-sequence", "-o", rejected.name], 1)
    require(failure, "composed typed byte graph" in failure.get("stderr", "")
            and not failure.get("stdout", "") and not os.path.lexists(rejected)
            and not os.path.lexists(outside.with_suffix("")),
            "proved outside-bound helper must not publish or retry another profile")

    dangling = work / "dangling-composed-typed-sequence"
    target = "unused-composed-typed-sequence-destination"
    dangling.symlink_to(target)
    failure = check(["./rable", "build", valid.name, "--profile", "typed-sequence", "-o", dangling.name], 1)
    require(failure, "output already exists" in failure.get("stderr", "")
            and not failure.get("stdout", "") and dangling.is_symlink()
            and os.readlink(dangling) == target and not os.path.lexists(work / target),
            "dangling composed typed sequence output was not rejected unchanged")


def smoke_whole_owner_loan_proof(work, report, check):
    # The documented shared/exclusive source is proof-only. Neither this
    # verification nor the deliberately false proof is a native build.
    path = "rable/examples/closed-typed-sequence/whole-owner-loan.rb"
    fixture = work / "whole-owner-loan.rb"
    shutil.copy2(ROOT / path, fixture)
    source_sha = digest(fixture)
    report["fixtures"][fixture.name] = {"repository_path": path, "sha256": source_sha}
    profile = "closed-whole-owner-loan-sequence-proof-only"
    proof = check(["./rable", "verify-sequence-module", fixture.name, "--json"], 0)
    verify_owner_sequence_json(proof, profile, True, declarations=3, returns=3,
                               owner_calls=6, owner_returns=0)
    require(proof, digest(fixture) == source_sha and not os.path.lexists(fixture.with_suffix("")),
            "proof-only loan command changed the source or produced an artifact")

    negative = work / "false-whole-owner-loan-contract.rb"
    source = fixture.read_bytes()
    old = b"ensures{result==0 || result==1 || result==2}"
    if source.count(old) != 1:
        raise ValueError("loan negative fixture no longer identifies one result contract")
    negative.write_bytes(source.replace(old, b"ensures{result==0}"))
    report["fixtures"][negative.name] = {"derived_from": fixture.name, "sha256": digest(negative)}
    refuted = check(["./rable", "verify-sequence-module", negative.name, "--json"], 1)
    verify_owner_sequence_json(refuted, profile, False)
    require(refuted, not os.path.lexists(negative.with_suffix("")),
            "refuted proof-only loan command produced an artifact")



def smoke_utf8_owner_proof(work, report, check):
    # This fixture combines the proved truncated-then-repaired UTF-8 bytes
    # E2 82 -> E2 82 AC with the exact identity-preserving String helper.
    # It runs the proof-only command, never a build or a native String child.
    path = "rable/examples/closed-typed-sequence/utf8-owner-roundtrip.rb"
    fixture = work / "utf8-owner-roundtrip.rb"
    shutil.copy2(ROOT / path, fixture)
    source_sha = digest(fixture)
    report["fixtures"][fixture.name] = {"repository_path": path, "sha256": source_sha}
    profile = "closed-utf8-owner-sequence-proof-only"
    proof = check(["./rable", "verify-sequence-module", fixture.name, "--json"], 0)
    verify_owner_sequence_json(proof, profile, True, declarations=2, returns=2,
                               owner_calls=1, owner_returns=1, normal_paths=2)
    try:
        result = json.loads(proof.get("stdout", ""))
        require(proof, isinstance(result, dict) and result.get("modeled_text_conversion_events") == 3,
                "expected Err, repaired Ok and explicit into-bytes on the one successful growth path")
    except ValueError:
        require(proof, False, "UTF-8 proof did not produce JSON")
    require(proof, digest(fixture) == source_sha and not os.path.lexists(fixture.with_suffix("")),
            "proof-only UTF-8 command changed the source or produced an artifact")

    negative = work / "false-utf8-owner-contract.rb"
    source = fixture.read_bytes()
    old = b"proof_cap(result)==proof_cap(old(text))"
    if source.count(old) != 1:
        raise ValueError("UTF-8 owner negative no longer identifies one helper capacity contract")
    negative.write_bytes(source.replace(old, b"proof_cap(result)==0"))
    negative_sha = digest(negative)
    report["fixtures"][negative.name] = {"derived_from": fixture.name, "sha256": negative_sha}
    refuted = check(["./rable", "verify-sequence-module", negative.name, "--json"], 1)
    verify_owner_sequence_json(refuted, profile, False)
    try:
        result = json.loads(refuted.get("stdout", ""))
        finding, = result["findings"]
        snapshot = finding["modeled_owner_return"]
        argument, = snapshot["arguments"]
        actual = snapshot["actual"]
        original = argument["owner"]
        returned = actual["owner"]
        prefix = [{"kind": "u8", "value": str(b)} for b in (226, 130, 172)]
        require(refuted, result.get("modeled_text_conversion_events") is None
                and finding["function"] == "keep" and finding["status"] == "refuted"
                and argument["mode"] == "take" and actual["mode"] == "owner"
                and original == returned
                and original["identity"] == 0 and original["flavor"] == "utf8-text"
                and original["shape"] == "U8" and original["capacity"] == 3
                and original["initialized_length"] == 3 and original["initialized_prefix"] == prefix,
                "expected the refuted helper's actual unchanged UTF-8 owner and initialized prefix")
    except (ValueError, KeyError, TypeError, AttributeError):
        require(refuted, False, "UTF-8 counterexample did not include a typed old/actual owner snapshot")
    require(refuted, digest(negative) == negative_sha and not os.path.lexists(negative.with_suffix("")),
            "refuted proof-only UTF-8 command changed the source or produced an artifact")



def observe_file_prefix_elf(work, elf, original_digest, content, expected):
    record = {"argv": [str(elf)], "input_hex": None if content is None else content.hex(),
              "expected_exit": expected, "runtime_path": "", "passed": False}
    try:
        require(record, digest(elf) == original_digest, "ELF changed before invocation")
        if record.get("mismatches"):
            return record
        # A fresh trusted directory contains only our ordinary fixture (or no
        # input.txt at all). Resolve the held test ELF outside that directory;
        # never run it in the caller's working directory or choose a user path.
        with tempfile.TemporaryDirectory(prefix="file-prefix-", dir=work) as directory:
            scratch = Path(directory)
            path = scratch / "input.txt"
            if content is not None:
                path.write_bytes(content)
                before = path.stat()
            stdin = scratch / "stdin-sentinel"
            sentinel = b"unused release file-prefix stdin"
            stdin.write_bytes(sentinel)
            with stdin.open("rb") as inp:
                process = subprocess.run(record["argv"], cwd=scratch, stdin=inp,
                                         capture_output=True, timeout=5, check=False,
                                         env={"PATH": "", "LC_ALL": "C"})
                consumed = inp.tell()
            if content is None:
                unchanged = not os.path.lexists(path)
            else:
                unchanged = (path.is_file() and not path.is_symlink()
                             and (path.stat().st_dev, path.stat().st_ino) == (before.st_dev, before.st_ino)
                             and path.read_bytes() == content)
            record.update(exit=process.returncode, stdout_hex=process.stdout.hex(),
                          stderr_hex=process.stderr.hex(), consumed_stdin=consumed,
                          fixture_unchanged=unchanged, elf_sha256=digest(elf), passed=True)
            require(record, process.returncode == expected, "unexpected process exit")
            require(record, not process.stdout and not process.stderr, "unexpected process output")
            require(record, consumed == 0 and stdin.read_bytes() == sentinel,
                    "unexpected stdin consumption or modification")
            require(record, unchanged, "scratch input file changed or was created")
            require(record, record["elf_sha256"] == original_digest,
                    "ELF changed after invocation")
    except (OSError, subprocess.TimeoutExpired) as error:
        record.update(error=str(error), passed=False)
    return record


def smoke_file_prefix_profile(work, report, check):
    path = "rable/examples/closed-file-prefix/main.rb"
    fixture = work / "file-prefix.rb"
    shutil.copy2(ROOT / path, fixture)
    report["fixtures"][fixture.name] = {"repository_path": path, "sha256": digest(fixture)}
    source = fixture.read_bytes()
    old = b"ensures { result <= 3 }"
    if source.count(old) != 1:
        raise ValueError("file prefix negative fixture no longer identifies one helper contract")
    negative = work / "false-file-prefix-contract.rb"
    negative.write_bytes(source.replace(old, b"ensures { result == 0 }"))
    report["fixtures"][negative.name] = {"derived_from": fixture.name, "sha256": digest(negative)}

    # The overbound compile-directory sentinel is deliberately different
    # from the controlled runtime fixture set. Check it is left unchanged.
    compile_input = work / "input.txt"
    sentinel = b"this is not a build fixture"
    with compile_input.open("xb") as stream:
        stream.write(sentinel)
    before = compile_input.stat()
    elf = work / "file-prefix"
    command = ["./rable", "build", fixture.name, "--profile", "file-prefix", "-o", elf.name]
    build = check(command, 0, timeout=180)
    summary = build.get("stdout", "")
    match = re.search(
        r"file-prefix profile; fixed input\.txt, capacity 16 bytes; "
        r"(\d+) complete modeled representative cases \((\d+) application, (\d+) transport\), "
        r"7 negative checks; modeled exits \[[\d, ]+\]; "
        r"6 controlled ordinary native exits \[131, 0, 1, 2, 3, 132\]", summary)
    require(build, match is not None, "expected bounded source-derived file prefix gate report")
    if match is not None:
        completed, application, transport = map(int, match.groups())
        require(build, application > 0 and transport > 0 and completed == application + transport
                and completed <= 96, "expected complete bounded representative partition")
    require(build, "finite representative validation, not exhaustive bytes or a physical resource trace." in summary
            and "Runtime opens fixed relative input.txt in a trusted working directory. Not a sandbox." in summary
            and not build.get("stderr", ""), "expected exact profile scope")
    build["compile_input_unchanged"] = (
        compile_input.is_file() and not compile_input.is_symlink()
        and (compile_input.stat().st_dev, compile_input.stat().st_ino) == (before.st_dev, before.st_ino)
        and compile_input.read_bytes() == sentinel)
    require(build, build["compile_input_unchanged"], "compile-directory input was changed")
    require(build, elf.is_file() and not elf.is_symlink() and (elf.stat().st_mode & 0o111) != 0,
            "expected a regular executable file prefix ELF")
    if build["passed"]:
        sha = digest(elf)
        metadata = elf_target(elf)
        report["generated_file_prefix_elf"] = {"sha256": sha, "bytes": elf.stat().st_size, "elf": metadata}
        require(build, metadata["type"] == "ET_EXEC", "expected the non-PIE file prefix executable")
    # Independent literal application exits: empty, one byte, and a full
    # prefix whose high packed word exceeds its low packed word; explicit
    # transport statuses for missing and overlong input. One ELF, no rebuild.
    cases = [(None, 131), (b"", 0), (b"7", 3), (b"0123456789abcdef", 2),
             (b"0123456789abcdefg", 132)]
    if build["passed"]:
        for content, expected in cases:
            report["checks"].append(observe_file_prefix_elf(work, elf, sha, content, expected))
        duplicate = check(command, 1)
        duplicate["elf_sha256"] = digest(elf) if elf.is_file() and not elf.is_symlink() else None
        require(duplicate, "output already exists" in duplicate.get("stderr", "")
                and not duplicate.get("stdout", "") and duplicate["elf_sha256"] == sha,
                "existing file prefix ELF was not rejected unchanged")
    else:
        for content, _ in cases:
            report["checks"].append({"argv": [str(elf)], "input_hex": None if content is None else content.hex(),
                                     "passed": False, "skipped": "file prefix build did not validate"})
        report["checks"].append({"argv": command, "passed": False,
                                 "skipped": "file prefix build did not validate"})

    rejected = work / "rejected-file-prefix-proof"
    failure = check(["./rable", "build", negative.name, "--profile", "file-prefix", "-o", rejected.name], 1)
    require(failure, "ordinary proof did not complete" in failure.get("stderr", "")
            and "Refuted" in failure.get("stderr", "") and not failure.get("stdout", "")
            and not os.path.lexists(rejected), "refuted file prefix proof must not publish or fall back")
    dangling = work / "dangling-file-prefix"
    target = "unused-file-prefix-destination"
    dangling.symlink_to(target)
    failure = check(["./rable", "build", fixture.name, "--profile", "file-prefix", "-o", dangling.name], 1)
    require(failure, "output already exists" in failure.get("stderr", "")
            and not failure.get("stdout", "") and dangling.is_symlink()
            and os.readlink(dangling) == target and not os.path.lexists(work / target),
            "dangling file prefix output was not rejected unchanged")




def smoke_model_build_profile(work, report, check, profile, repository_path,
                              old, false, summary, marker, fixed_file=False, case_name=None):
    """Compile and inspect only; never start this profile's generated ELF."""
    label = case_name if case_name is not None else profile
    directory = work / f"model-{label}"
    directory.mkdir()
    fixture = directory / "fixture.rb"
    shutil.copy2(ROOT / repository_path, fixture)
    source_bytes = fixture.read_bytes()
    source_sha = digest(fixture)
    name = f"model-{label}/fixture.rb"
    report["fixtures"][name] = {
        "repository_path": repository_path, "sha256": source_sha,
    }
    # This profile must not access the runtime file during compilation.
    # A missing destination makes even following the path impossible.
    input_path = directory / "input.txt"
    absent_target = directory / "missing-runtime-input"
    if fixed_file:
        input_path.symlink_to(absent_target.name)

    def run(source, output, status, timeout=90):
        return check(["../rable", "build", source, "--profile", profile,
                      "-o", output], status, timeout=timeout, cwd=directory)

    def unchanged_input(record):
        require(record, fixture.is_file() and not fixture.is_symlink()
                and fixture.read_bytes() == source_bytes and digest(fixture) == source_sha,
                "model-only build changed the source fixture")
        if fixed_file:
            require(record, input_path.is_symlink()
                    and os.readlink(input_path) == absent_target.name
                    and not os.path.lexists(absent_target),
                    "model-only file fold changed the unavailable runtime input")

    elf = directory / "program"
    built = run(fixture.name, elf.name, 0, timeout=180)
    stdout = built.get("stdout", "")
    require(built, re.search(summary, stdout, re.MULTILINE) is not None
            and marker in stdout and "controlled ordinary native exit" not in stdout
            and not built.get("stderr", ""),
            "missing exact model-only build summary or wrong execution scope")
    # Header metadata and bytes, not a Linux or emulator process observation.
    identity = None
    if built["passed"] and elf.is_file() and not elf.is_symlink():
        meta = elf.lstat()
        target = elf_target(elf)
        require(built, target["type"] == "ET_EXEC" and meta.st_nlink == 1
                and (meta.st_mode & 0o7777) == 0o500,
                "expected fresh static-profile executable artifact")
        identity = (meta.st_dev, meta.st_ino, meta.st_size, digest(elf),
                    meta.st_mode & 0o7777, meta.st_nlink)
        report.setdefault("generated_model_artifacts", {})[label] = {
            "sha256": identity[3], "bytes": identity[2], "elf": target,
            "execution": "not executed by this smoke; compiler model validation reported",
        }
    else:
        require(built, False, "model-only build did not produce the expected ELF")
    unchanged_input(built)

    # Guard the actual published bytes; no-clobber must not reroute.
    def unchanged_output(record):
        actual = None
        if elf.is_file() and not elf.is_symlink():
            meta = elf.lstat()
            actual = (meta.st_dev, meta.st_ino, meta.st_size, digest(elf),
                      meta.st_mode & 0o7777, meta.st_nlink)
        require(record, identity is not None and actual == identity,
                "published model artifact identity, mode or hash changed")

    duplicate = run(fixture.name, elf.name, 1)
    unchanged_output(duplicate)
    require(duplicate, identity is not None
            and "already exists" in duplicate.get("stderr", "")
            and not duplicate.get("stdout", ""),
            "existing model artifact was not rejected unchanged")
    unchanged_input(duplicate)

    bad = directory / "false-contract.rb"
    original = fixture.read_bytes()
    if original.count(old) != 1:
        raise ValueError(f"{profile}: false contract fixture no longer identifies one clause")
    bad_bytes = original.replace(old, false)
    bad.write_bytes(bad_bytes)
    report["fixtures"][f"model-{label}/false-contract.rb"] = {
        "derived_from": name, "sha256": digest(bad),
    }
    rejected = directory / "rejected"
    negative = run(bad.name, rejected.name, 1)
    require(negative, "refuted" in negative.get("stderr", "").lower()
            and not negative.get("stdout", "") and not os.path.lexists(rejected)
            and not os.path.lexists(bad.with_suffix("")),
            "false model contract was not refuted without producing an artifact")
    require(negative, bad.is_file() and not bad.is_symlink() and bad.read_bytes() == bad_bytes,
            "model-only build changed the refuted source fixture")
    unchanged_input(negative)
    unchanged_output(negative)

    dangling = directory / "dangling"
    unused = directory / "unused-output"
    dangling.symlink_to(unused.name)
    collision = run(fixture.name, dangling.name, 1)
    require(collision, "already exists" in collision.get("stderr", "")
            and not collision.get("stdout", "") and dangling.is_symlink()
            and os.readlink(dangling) == unused.name and not os.path.lexists(unused),
            "dangling model output was not rejected unchanged")
    unchanged_input(collision)
    unchanged_output(collision)


def smoke_heap_map_profile(work, report, check, *, slots256=False):
    """Inspect fixed public map builds; none of their ELFs is invoked."""
    fixture_root = "rable/compiler/rable-codegen/tests/fixtures/"
    marker = (
        "Exact finite source/reference/decoded image validation; the generated ELF "
        "was not executed during compilation. Not arbitrary heap, generic HashMap, "
        "or OS/allocator refinement."
    )
    # Literal source-derived oracle: selected maximum, number of positive
    # reserve sites, short completion/incompletion counts and normal exit.
    # No value is taken from a compiler-generated report or the emitted ELF.
    fixtures = [
        ("collision", "public_heap_map_collision.rb", 8, 1, 0, 1, 37),
        ("retry", "public_heap_map_retry.rb", 8, 2, 1, 2, 11),
        ("16", "public_heap_map_16.rb", 16, 1, 0, 1, 61),
        ("64", "public_heap_map_64.rb", 64, 3, 0, 7, 107),
    ]
    if slots256:
        # The 128 reserve precedes both insertions, so key255 survives with
        # value113 iff that reserve succeeds. The 256 reserve always wants
        # growth, even if the earlier allocation was denied; each shorter
        # schedule is incomplete. Independent complete exits: 0,0,113,113.
        fixtures = [("256", "public_heap_map_256.rb", 256, 2, 0, 3, 113)]
    for case, path, tier, growth, complete, incomplete, status in fixtures:
        summary = (
            "built program: bounded heap-map profile; u64/u64 Copy keys/values, "
            "capacities 0/2/4/8/16/32/64/128/256; "
            f"selected tier {tier} slots; {1 << growth} full modeled allocation histories "
            f"(maximum {growth} positive reserve sites), {complete} shorter complete "
            f"and {incomplete} shorter incomplete histories; modeled ordinary exit {status}; "
            f"modeled exits [0, {status}]\n{marker}"
        )
        smoke_model_build_profile(
            work, report, check, "heap-map", fixture_root + path,
            f"result==0 || result=={status}".encode(), b"result==0",
            r"\A" + re.escape(summary) + r"\n?\Z", marker,
            case_name=f"heap-map-{case}",
        )


def smoke_sparse_heap_map_4096_profile(work, report, check):
    """Compile the fixed sparse public map; never invoke its generated ELF."""
    marker = (
        "Exact finite source/reference/decoded image validation; the generated ELF "
        "was not executed during compilation. Not arbitrary heap, generic HashMap, "
        "or OS/allocator refinement."
    )
    # Independent literal oracle: grant512 admits both colliding keys
    # 511 and4607, removal leaves a hole, and the same-key replacement
    # changes 4607 to89. Reserve4096 always needs growth; whether granted
    # or denied it preserves the prior member. If grant512 was denied, both
    # puts and replacement fail on the empty table and a later grant4096
    # cannot recreate them. Complete DD,DA,AD,AA results 0,0,89,89.
    # Three shorter schedules all stop on a requested missing response.
    summary = (
        "built program: bounded heap-map profile; u64/u64 Copy keys/values, "
        "capacities 0/2/4/8/16/32/64/128/256/512/1024/2048/4096; "
        "sparse max 16 operations and two positive reserve sites; "
        "selected tier 4096 slots; 4 full modeled allocation histories "
        "(maximum 2 positive reserve sites), 0 shorter complete and "
        "3 shorter incomplete histories; modeled ordinary exit 89; "
        f"modeled exits [0, 89]\n{marker}"
    )
    smoke_model_build_profile(
        work, report, check, "heap-map",
        "rable/compiler/rable-codegen/tests/fixtures/public_heap_map_4096.rb",
        b"result==0 || result==89", b"result==0",
        r"\A" + re.escape(summary) + r"\n?\Z", marker,
        case_name="heap-map-sparse4096",
    )


def smoke_typed_heap_map_profile(work, report, check):
    """Compile the two fixed typed maps; inspect but never invoke their ELFs."""
    fixture_root = "rable/compiler/rable-codegen/tests/fixtures/"
    marker = (
        "Exact finite source/reference/decoded image validation; the generated ELF "
        "was not executed during compilation. Not arbitrary heap, generic HashMap, "
        "or OS/allocator refinement."
    )
    # Independent literal oracle. For bool/i16 the first reserve either
    # enables replacing the negative value at false (lookup hit, status1)
    # or leaves the empty map (status0); one full D/A pair and one missing
    # prefix. For i16/u8, capacity2 precedes the insertion at -1, then
    # capacity4 is always a positive growth attempt. Value91 survives
    # success or denial of growth iff the first reserve succeeded.
    # Complete exits 0,0,91,91 in DD,DA,AD,AA order; all shorter
    # schedules are missing responses. Report dialect is typed Slots8,
    # regardless of the actual smaller literal capacity.
    fixtures = [
        ("typed-status", "public_typed_heap_map_status.rb", "u64", 1, 1),
        ("typed-payload", "public_typed_heap_map_payload.rb", "u8", 2, 91),
    ]
    for case, path, return_type, growth, status in fixtures:
        summary = (
            "built program: bounded heap-map profile; "
            "typed bool/u8/i16/u64 Copy keys/values, capacities 0/2/4/8; "
            f"selected tier 8 slots; {1 << growth} full modeled allocation histories "
            f"(maximum {growth} positive reserve sites), 0 shorter complete "
            f"and {(1 << growth) - 1} shorter incomplete histories; "
            f"modeled ordinary exit {status}; modeled exits [0, {status}]\n{marker}"
        )
        false = f"result==cast::<{return_type}>(0)"
        smoke_model_build_profile(
            work, report, check, "heap-map", fixture_root + path,
            f"{false} || result==cast::<{return_type}>({status})".encode(), false.encode(),
            r"\A" + re.escape(summary) + r"\n?\Z", marker,
            case_name=f"heap-map-{case}",
        )


def smoke_heap_set_profile(work, report, check):
    """Compile fixed public Set sources; never invoke their generated ELFs."""
    marker = (
        "Exact finite source/reference/decoded image validation; the generated ELF "
        "was not executed during compilation. Duplicate insertion is read-only. "
        "Not arbitrary heap, generic HashSet, or OS/allocator refinement."
    )
    fixture_root = "rable/compiler/rable-codegen/tests/fixtures/"
    # Independent literal oracle. u8 status: if reserve4 succeeds,
    # insertion of 255 then duplicate returns status1 and reserve2 is
    # a no-op, leaving any second response unused. If reserve4 is denied,
    # both insertions report full status2; reserve2 needs a response but
    # cannot change the prior duplicate result. DD/DA/AD/AA=2/2/1/1,
    # short [A] completes1; [] and [D] are incomplete.
    # bool presence: reserve2 grant allows inserting and removing false
    # (removed true), denial leaves empty (removed false). D/A=0/1;
    # empty prefix is incomplete. Move/drop happens in both complete cases.
    fixtures = [
        ("status", "public_heap_set_status.rb", 2, 1, 2, [1, 2],
         b"result==cast::<u64>(1) || result==cast::<u64>(2)", b"result==cast::<u64>(1)"),
        ("presence", "public_heap_set_presence.rb", 1, 0, 1, [0, 1],
         b"result==true || result==false", b"result==false"),
    ]
    for case, path, growth, complete, incomplete, exits, old, false in fixtures:
        summary = (
            "built program: bounded heap-set profile; bool/u8/i16/u64 Copy keys, "
            "capacities 0/2/4/8; "
            f"selected tier 8 slots; {1 << growth} full modeled allocation histories "
            f"(maximum {growth} positive reserve sites), {complete} shorter complete "
            f"and {incomplete} shorter incomplete histories; modeled ordinary exit 1; "
            f"modeled exits {exits}\n{marker}"
        )
        smoke_model_build_profile(
            work, report, check, "heap-set", fixture_root + path,
            old, false, r"\A" + re.escape(summary) + r"\n?\Z", marker,
            case_name=f"heap-set-{case}",
        )


def smoke_new_model_profiles(options, work, report, check):
    if options.text_profile:
        smoke_model_build_profile(
            work, report, check, "text",
            "rable/examples/closed-typed-sequence/text-status.rb",
            b"result==20 || result==42 || result==43", b"result==43",
            r"^built program: bounded closed text profile; 2 complete modeled allocation histories \(maximum 1 positive growth responses\), 0 short completed and 1 short exhausted histories; modeled ordinary exit 42$",
            "Exact finite decoded-image validation; the emitted artifact was not executed during compilation.",
        )
    if options.mixed_typed_sequence_profile:
        smoke_model_build_profile(
            work, report, check, "typed-sequence",
            "rable/examples/closed-typed-sequence/mixed-status.rb",
            b"result==17 || result==41", b"result==99",
            r"^built program: typed-sequence profile, mixed; 2 full modeled allocation histories \(maximum 1 positive growth responses\), 0 shorter complete and 1 shorter incomplete histories; modeled normal exit 41$",
            "No generated process was executed during compilation.",
        )
    if options.scoped_loan_profile:
        smoke_model_build_profile(
            work, report, check, "scoped-loan",
            "rable/examples/closed-typed-sequence/scoped-loan-status.rb",
            b"result==173", b"result==172",
            r"^built program: scoped-loan profile; 2 complete and 1 shorter modeled allocation histories \(maximum 1 positive growth responses\); modeled ordinary exit 173$",
            "Bounded scoped-loan model validation only; this build did not execute the generated ELF.",
        )
    if options.file_fold_profile:
        # Independent literal expected checksum statuses for the fixed corpus:
        # one patterned stream with selected lengths, two uniform full files,
        # and the distinct existing transport statuses.
        data = bytes((i * 173 + 255) % 256 for i in range(4096))
        exits = sorted({sum(data[:n]) % 128 for n in (0, 1, 15, 16, 17, 257, 4095, 4096)}
                       | {0, (ord("A") * 4096) % 128, 130, 131, 132, 133, 135})
        smoke_model_build_profile(
            work, report, check, "file-fold", "rable/examples/bounded-file-fold/main.rb",
            b"requires{last.check<=127}\n    ensures{result<=127}",
            b"requires{last.check<=127}\n    ensures{result==128}",
            r"^built program: file-fold profile; fixed input\.txt, capacity 4096 bytes; 48 complete modeled representative cases \(18 application, 30 transport\), 2 negative checks; modeled exits "
            + re.escape(str(exits)) + r"$",
            "No generated process or runtime input access during compilation.",
            fixed_file=True,
        )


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

        def check(argv, exit_code, timeout=30, cwd=None):
            directory = work if cwd is None else cwd
            record = observe(directory, argv, exit_code, timeout)
            if cwd is not None:
                record["working_directory"] = cwd.relative_to(work).as_posix()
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
        if options.line_report:
            smoke_line_report(work, report, check)
        if options.stream_report:
            smoke_stream_report(work, report, check)
        if options.resource_profile:
            smoke_resource_profile(work, report, check)
        if options.typed_sequence_profile:
            smoke_typed_sequence_profile(work, report, check)
        if options.file_prefix_profile:
            smoke_file_prefix_profile(work, report, check)
        if options.composed_typed_sequence_profile:
            smoke_composed_typed_sequence_profile(work, report, check)
        if options.whole_owner_loan_proof:
            smoke_whole_owner_loan_proof(work, report, check)
        if options.utf8_owner_proof:
            smoke_utf8_owner_proof(work, report, check)
        smoke_new_model_profiles(options, work, report, check)
        if options.heap_map_profile:
            smoke_heap_map_profile(work, report, check)
        if options.heap_map_256_profile:
            smoke_heap_map_profile(work, report, check, slots256=True)
        if options.typed_heap_map_profile:
            smoke_typed_heap_map_profile(work, report, check)
        if options.heap_map_4096_profile:
            smoke_sparse_heap_map_4096_profile(work, report, check)
        if options.heap_set_profile:
            smoke_heap_set_profile(work, report, check)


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
    parser.add_argument("--line-report", action="store_true",
                        help="also smoke the dedicated native bounded line report route")
    parser.add_argument("--stream-report", action="store_true",
                        help="also smoke the dedicated native bounded stateful stream report route")
    parser.add_argument("--resource-profile", action="store_true",
                        help="also smoke the explicit bounded closed resource build profile")
    parser.add_argument("--typed-sequence-profile", action="store_true",
                        help="also smoke the explicit bounded closed typed sequence build profile")
    parser.add_argument("--file-prefix-profile", action="store_true",
                        help="also smoke the explicit bounded fixed file prefix build profile")
    parser.add_argument("--composed-typed-sequence-profile", action="store_true",
                        help="also smoke closed fresh-owner and Take/return typed sequence helpers")
    parser.add_argument("--whole-owner-loan-proof", action="store_true",
                        help="also smoke proof-only shared/exclusive typed sequence calls")
    parser.add_argument("--utf8-owner-proof", action="store_true",
                        help="also smoke proof-only scoped UTF-8 owner conversion and helper return")
    parser.add_argument("--text-profile", action="store_true",
                        help="also compile and inspect the bounded model-only Text profile")
    parser.add_argument("--mixed-typed-sequence-profile", action="store_true",
                        help="also compile and inspect the model-only one-frame mixed mutation profile")
    parser.add_argument("--scoped-loan-profile", action="store_true",
                        help="also compile and inspect the bounded model-only scoped-loan profile")
    parser.add_argument("--file-fold-profile", action="store_true",
                        help="also compile and inspect the sampled model-only fixed file-fold profile")
    parser.add_argument("--heap-map-profile", action="store_true",
                        help="also compile and inspect four bounded model-only heap-map programs")
    parser.add_argument("--heap-map-256-profile", action="store_true",
                        help="also compile and inspect the fixed public 256-slot heap-map program")
    parser.add_argument("--typed-heap-map-profile", action="store_true",
                        help="also compile and inspect two fixed public typed Slots8 heap-map programs")
    parser.add_argument("--heap-map-4096-profile", action="store_true",
                        help="also compile and inspect one fixed public sparse 4096-slot heap-map program")
    parser.add_argument("--heap-set-profile", action="store_true",
                        help="also compile and inspect two fixed public typed Slots8 HashSet programs")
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
    expected_checks = (7 + (7 if options.typed_byte_stdio else 0) + (11 if options.line_report else 0)
                       + (13 if options.stream_report else 0) + (13 if options.resource_profile else 0)
                       + (25 if options.typed_sequence_profile else 0)
                       + (9 if options.file_prefix_profile else 0)
                       + (13 if options.composed_typed_sequence_profile else 0)
                       + (2 if options.whole_owner_loan_proof else 0)
                       + (2 if options.utf8_owner_proof else 0)
                       + (4 if options.text_profile else 0)
                       + (4 if options.mixed_typed_sequence_profile else 0)
                       + (4 if options.scoped_loan_profile else 0)
                       + (4 if options.file_fold_profile else 0)
                       + (16 if options.heap_map_profile else 0)
                       + (4 if options.heap_map_256_profile else 0)
                       + (8 if options.typed_heap_map_profile else 0)
                       + (4 if options.heap_map_4096_profile else 0)
                       + (8 if options.heap_set_profile else 0))
    report["passed"] = ("error" not in report and len(report["checks"]) == expected_checks
                        and all(check["passed"] for check in report["checks"]))
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
