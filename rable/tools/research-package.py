#!/usr/bin/env python3
"""Create or byte-check the offline research binary package; never run its tools."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
PREFIX = "rable-linux-x86_64/"
# Repository paths and their package names; all text comes from the Git objects.
SOURCES = {
    "LICENSE": "LICENSE",
    "NOTICE": "NOTICE",
    "SECURITY.md": "SECURITY.md",
    "rable/Cargo.lock": "lockfiles/rable.lock",
    "tessera/Cargo.lock": "lockfiles/tessera.lock",
    "rable/examples/answer.rb": "examples/answer.rb",
    "rable/examples/negative/off_by_one.rb": "examples/off_by_one.rb",
    "tessera/examples/identity.rproof": "examples/identity.rproof",
    "tessera/examples/wrong_refl.rproof": "examples/wrong_refl.rproof",
}


def git_obj(*args):
    run = subprocess.run(["git", "-C", str(ROOT), "cat-file", *args],
                         capture_output=True, check=False)
    if run.returncode:
        raise ValueError(f"Git object unavailable: {args[-1]}")
    return run.stdout


def version(lock, name):
    packages = tomllib.loads(lock.decode())["package"]
    return next(p["version"] for p in packages if p["name"] == name and "source" not in p)


class DigestWriter:
    """Hash the exact archive bytes; optionally persist the same stream."""
    def __init__(self, output):
        self.hash = hashlib.sha256()
        self.output = output

    def write(self, data):
        if self.output is not None:
            self.output.write(data)
        self.hash.update(data)
        return len(data)


class DigestReader:
    def __init__(self, source):
        self.source = source
        self.hash = hashlib.sha256()

    def read(self, size):
        data = self.source.read(size)
        self.hash.update(data)
        return data


def add(archive, path, source, size, mode):
    info = tarfile.TarInfo(PREFIX + path)
    # TarInfo defaults to zero time/uid/gid and empty uname/gname.
    info.mode, info.size = mode, size
    reader = DigestReader(source)
    archive.addfile(info, reader)
    if source.read(1):
        raise ValueError(f"{path}: size changed during packaging")
    return {"bytes": size, "sha256": reader.hash.hexdigest()}


def package(options, output):
    sha = options.candidate_sha.lower()
    if not re.fullmatch(r"[a-f0-9]{40}", sha) or git_obj("-t", sha).strip() != b"commit":
        raise ValueError("expected a full SHA-1 of a locally available commit")
    texts = {name: git_obj("blob", f"{sha}:{path}") for path, name in SOURCES.items()}
    manifest = {
        "schema_version": 1,
        "candidate_sha": sha,
        "target_claim": "x86_64-unknown-linux-gnu",
        "source_versions": {
            "rable": version(texts["lockfiles/rable.lock"], "rable-cli"),
            "tessera": version(texts["lockfiles/tessera.lock"], "tessera"),
        },
        "members": {},
    }
    binaries = {"bin/rable": options.rable, "bin/tessera": options.tessera}
    out = DigestWriter(output)
    with tarfile.open(fileobj=out, mode="w|", format=tarfile.USTAR_FORMAT) as archive:
        for name in sorted(texts.keys() | binaries.keys()):
            if name in texts:
                data = texts[name]
                record = add(archive, name, io.BytesIO(data), len(data), 0o644)
            else:
                path = binaries[name]
                if not path.is_file():
                    raise ValueError(f"{name}: expected an existing regular binary file")
                with path.open("rb") as source:
                    st = os.fstat(source.fileno())
                    if not stat.S_ISREG(st.st_mode) or not st.st_size:
                        raise ValueError(f"{name}: expected a nonempty regular binary file")
                    record = add(archive, name, source, st.st_size, 0o755)
            manifest["members"][name] = record
        data = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
        add(archive, "manifest.json", io.BytesIO(data), len(data), 0o644)
    return out.hash.hexdigest()


def create(options):
    path = options.archive
    # Stage beside the destination, then publish only a complete tar, without
    # replacing an existing file. Local output filesystem must support hard links.
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        temporary = Path(out.name)
    try:
        with temporary.open("wb") as out:
            digest = package(options, out)
        os.link(temporary, path)
        return digest
    finally:
        temporary.unlink()


def check(options):
    # Re-derive the entire expected byte stream, including tar metadata and
    # padding. No temporary archive, extraction, or trust in an embedded digest.
    expected = package(options, None)
    with options.archive.open("rb") as archive:
        actual = hashlib.file_digest(archive, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"package differs: expected {expected}, observed {actual}")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["create", "check"])
    parser.add_argument("archive", type=Path)
    parser.add_argument("--candidate-sha", required=True, help="exact source commit for metadata")
    parser.add_argument("--rable", type=Path, required=True, help="reference Rable executable")
    parser.add_argument("--tessera", type=Path, required=True, help="reference Tessera executable")
    options = parser.parse_args()
    try:
        digest = create(options) if options.action == "create" else check(options)
    except (OSError, ValueError, KeyError, StopIteration, tarfile.TarError) as error:
        print(f"package {options.action} failed: {error}", file=sys.stderr)
        return 1
    print(f"{digest}  {options.archive}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
