#!/usr/bin/env python3
"""Exercise the distribution interface with tiny inert local byte fixtures."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
TOOL = ROOT / "rable/tools/research-package.py"


class PackageTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.rable = self.work / "first"
        self.tessera = self.work / "second"
        self.rable.write_bytes(b"fixture rable\x00")
        self.tessera.write_bytes(b"fixture tessera\x00")
        self.archive = self.work / "candidate.tar"
        self.sha = subprocess.check_output(
            ["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()

    def cli(self, action, archive=None, sha=None, success=True):
        result = subprocess.run(
            [sys.executable, str(TOOL), action, str(archive or self.archive),
             "--candidate-sha", sha or self.sha, "--rable", str(self.rable),
             "--tessera", str(self.tessera)], cwd=self.work, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0 if success else 1, result.stderr)
        return result

    def test_equal_input_bytes_give_equal_archive(self):
        self.cli("create")
        other = self.work / "replica.tar"
        os.utime(self.rable, (100, 100))
        self.rable.rename(self.work / "unrelated name")
        self.rable = self.work / "unrelated name"
        self.cli("create", other)
        self.assertEqual(self.archive.read_bytes(), other.read_bytes())
        self.cli("check")
        with tarfile.open(other) as t:
            members = {m.name.removeprefix("rable-linux-x86_64/"): m for m in t}
            manifest = json.load(t.extractfile(members["manifest.json"]))
            self.assertEqual(manifest["candidate_sha"], self.sha)
            for name, info in members.items():
                self.assertEqual((info.mtime, info.uid, info.gid), (0, 0, 0))
                self.assertEqual(info.mode, 0o755 if name.startswith("bin/") else 0o644)
                if name != "manifest.json":
                    data = t.extractfile(info).read()
                    self.assertEqual(manifest["members"][name],
                                     {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()})
            license_blob = subprocess.check_output(["git", "-C", str(ROOT), "cat-file",
                                                     "blob", f"{self.sha}:LICENSE"])
            self.assertEqual(t.extractfile(members["LICENSE"]).read(), license_blob)
            self.assertNotIn("NOTICE", members)
            security_blob = subprocess.check_output(["git", "-C", str(ROOT), "cat-file",
                                                      "blob", f"{self.sha}:.github/SECURITY.md"])
            self.assertEqual(t.extractfile(members["SECURITY.md"]).read(), security_blob)

    def test_changed_binary_does_not_match(self):
        self.cli("create")
        self.tessera.write_bytes(b"different tools")
        self.assertIn("package differs", self.cli("check", success=False).stderr)

    def test_stale_manifest_and_trailing_bytes_do_not_match(self):
        self.cli("create")
        initial = self.archive.read_bytes()
        self.assertIn(self.sha.encode(), initial)
        self.archive.write_bytes(initial.replace(self.sha.encode(), b"0" * 40))
        self.cli("check", success=False)
        self.archive.write_bytes(initial + b"\x00")
        self.cli("check", success=False)

    def test_no_partial_output_or_overwrite(self):
        self.tessera.write_bytes(b"")
        self.cli("create", success=False)
        self.assertFalse(self.archive.exists())
        self.tessera.write_bytes(b"tool")
        self.cli("create", sha="HEAD", success=False)
        self.assertFalse(self.archive.exists())
        self.archive.write_bytes(b"keep existing")
        self.cli("create", success=False)
        self.assertEqual(self.archive.read_bytes(), b"keep existing")


if __name__ == "__main__":
    unittest.main()
