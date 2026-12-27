#!/usr/bin/env python3
"""Independent bounded binary sensor packet acceptance, one public ELF."""
import hashlib
import os
import pathlib
import struct
import sys
import subprocess
import tempfile
from collections import Counter

source = pathlib.Path(__file__).resolve().parents[2] / 'examples/file-temperature-packet/main.rb'
if len(sys.argv) != 2:
    raise SystemExit('usage: check-file-temperature-packet.py DRIVER')
compiler = pathlib.Path(sys.argv[1]).resolve(strict=True)
assert compiler.is_file()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def oracle(content):
    if content is None:
        return 131
    if len(content) > 16:
        return 132
    if len(content) != 4:
        return 3
    first, second = struct.unpack('<hh', content)
    return 1 if first < 20 and second < 20 else 2 if first > 80 and second > 80 else 0

literal = [(None, 131), (b'', 3), (bytes.fromhex('13'), 3)]
literal += [(bytes.fromhex(data), expected) for data, expected in [
    ('13001300', 1), ('eaff1300', 1), ('0080ffff', 1), ('14001300', 0),
    ('14005000', 0), ('51005000', 0), ('51005100', 2), ('5b005c00', 2),
    ('ff7f5100', 2), ('ffff5100', 0), ('5100ffff', 0), ('1300130000', 3)]]
literal += [(bytes(16), 3), (bytes(17), 132)]
assert len(literal) == 17
assert all(oracle(data) == expected for data, expected in literal)
values = [-32768, -1, 0, 19, 20, 21, 79, 80, 81, 32767]
pairs = [struct.pack('<hh', a, b) for a in values for b in values]
cases = literal + [(data, oracle(data)) for data in pairs] + [(bytes(n), oracle(bytes(n))) for n in range(18)]
assert len(cases) == 135
with tempfile.TemporaryDirectory(prefix='packet-acceptance-') as name:
    work = pathlib.Path(name)
    copied = work / 'packet.rb'
    copied.write_bytes(source.read_bytes())
    sentinel = work / 'input.txt'
    sentinel.write_bytes(b'compile-directory sentinel, not a sensor packet')
    before = (sentinel.stat().st_ino, sentinel.read_bytes())
    elf = work / 'packet'
    command = [str(compiler), 'build', str(copied), '--profile', 'file-prefix', '-o', str(elf)]
    built = subprocess.run(command, cwd=work, capture_output=True, timeout=180, check=False)
    print(built.stdout.decode(), end='')
    assert built.returncode == 0 and not built.stderr, built.stderr.decode(errors='replace')
    assert b'82 complete modeled representative cases' in built.stdout and b'7 negative checks' in built.stdout
    assert b'6 controlled ordinary native exits [131, 3, 3, 3, 3, 132]' in built.stdout
    assert before == (sentinel.stat().st_ino, sentinel.read_bytes())
    assert elf.is_file() and not elf.is_symlink() and elf.read_bytes()[:6] == b'\x7fELF\x02\x01'
    digest = sha(elf)
    size = elf.stat().st_size
    counts = Counter()
    for content, expected in cases:
        with tempfile.TemporaryDirectory(prefix='trusted-', dir=work) as row:
            scratch = pathlib.Path(row)
            path = scratch / 'input.txt'
            if content is not None:
                path.write_bytes(content)
                original = path.stat()
            stdin = scratch / 'stdin'
            stdin.write_bytes(b'unused')
            with stdin.open('rb') as inp:
                proc = subprocess.run([str(elf)], cwd=scratch, stdin=inp, capture_output=True,
                                      timeout=5, check=False, env={'PATH': '', 'LC_ALL': 'C'})
                assert inp.tell() == 0
            assert stdin.read_bytes() == b'unused'
            assert proc.returncode == expected and not proc.stdout and not proc.stderr, (content, expected, proc.returncode, proc.stderr)
            if content is None:
                assert not os.path.lexists(path)
            else:
                assert not path.is_symlink() and (path.stat().st_dev, path.stat().st_ino) == (original.st_dev, original.st_ino)
                assert path.read_bytes() == content
            assert sha(elf) == digest
            counts[expected] += 1
    duplicate = subprocess.run(command, cwd=work, capture_output=True, timeout=30, check=False)
    assert duplicate.returncode == 1 and not duplicate.stdout and b'output already exists' in duplicate.stderr and sha(elf) == digest
    false = work / 'false.rb'
    old = b'ensures { result <= 3 }'
    assert copied.read_bytes().count(old) == 1
    false.write_bytes(copied.read_bytes().replace(old, b'ensures { result == 0 }'))
    rejected = work / 'rejected'
    failure = subprocess.run([str(compiler), 'build', str(false), '--profile', 'file-prefix', '-o', str(rejected)],
                             cwd=work, capture_output=True, timeout=30, check=False)
    assert failure.returncode == 1 and not failure.stdout and b'Refuted' in failure.stderr and not os.path.lexists(rejected)
    assert before == (sentinel.stat().st_ino, sentinel.read_bytes())
    print(f'PASS {len(cases)} native reuse observations, counts={dict(sorted(counts.items()))}, ELF bytes={size}, SHA256={digest}; false contract and no-clobber passed')
