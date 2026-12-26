#!/usr/bin/env python3
"""Independent controlled acceptance for a public bounded stream-report command.

This explicit test is not a default smoke or an unrestricted native I/O test.
Only benign, private file-backed observations are started after the public
checked build and the independent source-reference comparison have succeeded.
"""
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


FULL = bytes((0,1,2,3,4,5,6,7,128,129,130,131,252,253,254,255))
STOPS = {"empty_eof":0, "partial_eof":1, "overflow":2, "read_error":3,
         "application_stop":4, "line_limit":5, "write_error":6}
SUMMARY = re.compile(
    r"(\d+) decoded completed streams, (\d+) modeled write failures, "
    r"(\d+) modeled incomplete schedules; (\d+) controlled native completed streams, "
    r"(\d+) controlled initial read errors, (\d+) controlled initial write errors; "
    r"(\d+) model-only completed cases"
)


@dataclass(frozen=True)
class Case:
    name: str
    data: bytes
    output: bytes
    stop: str
    consumed: int
    state: dict
    input_error: bool = False
    output_error: bool = False

    @property
    def terminal(self):
        return "error" if self.input_error else "eof"

    @property
    def actual_terminal_read(self):
        return self.stop in ("empty_eof", "partial_eof", "read_error")

    @property
    def replies(self):
        # A read-only stdout only controls the first GLOBAL attempted write,
        # or deliberately proves that a zero-length report needs no write.
        if self.output_error:
            assert not self.output
            return ["error"]
        return ["p1"] * len(self.output)


def temperature(streak):
    return {"low":20,"high":80,"streak":streak}


def raw(count):
    return {"count":count,"signed":127 if count % 2 else -128}


def fixtures(profile):
    if profile == "temperature":
        return [
            Case("cross-line opening", b"91\n92\n93\n70\n", b"no new alarm\nopen above 0\nno new alarm\nno new alarm\n", "empty_eof",12,temperature(0)),
            Case("malformed resets continuity", b"91\nbad\n92\n93", b"no new alarm\nmalformed\nno new alarm\nopen above 0\n", "partial_eof",12,temperature(2)),
            Case("empty EOF", b"",b"","empty_eof",0,temperature(0)),
            Case("empty LF", b"\n",b"no new alarm\n","empty_eof",1,temperature(0)),
            Case("below then opening index three", b"19\n18\n80\n70 70 91 92", b"no new alarm\nopen below 0\nno new alarm\nopen above 3\n", "partial_eof",20,temperature(2)),
            Case("distinct parse failures",b"bad\n32768\n1 2 3 4 5\n",b"malformed\nout of range\ninvalid count\n","empty_eof",20,temperature(0)),
            Case("overlong leaves same-line suffix",b"91\n92"+b" "*15+b"\n93\n",b"no new alarm\nline too long\n","overflow",20,temperature(1)),
            Case("full 32-line cap",(b"91"+b" "*14+b"\n")*32+b"70\n",b"no new alarm\nopen above 0\n"+b"no new alarm\n"*30,"line_limit",544,temperature(2)),
            Case("initial read error",b"",b"read error\n","read_error",0,temperature(0),input_error=True),
            Case("initial write error",b"91\n92\n",b"","write_error",3,temperature(0),output_error=True),
        ]
    assert profile == "raw"
    return [
        Case("application stop and source status255",b"X\nY\n",b"X","application_stop",2,raw(1)),
        Case("empty EOF bypass",b"",b"","empty_eof",0,raw(0)),
        Case("zero extent with read-only output",b"\n",b"","empty_eof",1,raw(1),output_error=True),
        Case("binary 16 bytes, LF and partial EOF",b"\n"+FULL+b"\nA",FULL+b"A","partial_eof",19,raw(3)),
        Case("binary overflow",FULL+b"Xnext\n",FULL,"overflow",17,raw(1)),
        Case("initial read error, zero output",b"",b"","read_error",0,raw(1),input_error=True),
        # No prior global write: a committed empty LF required zero output.
        Case("first write error after empty report",b"\n"+FULL+b"\nnext\n",b"","write_error",18,raw(1),output_error=True),
    ]


def model_check(cli, source, profile, cases):
    subprocess.run([cli,"verify-stream-transition",source],check=True,capture_output=True,timeout=300)
    args=[cli,"interpret-stream-transition",source]
    for case in cases:
        args.extend([case.data.hex()+":"+case.terminal, ",".join(case.replies) or "none"])
    run=subprocess.run(args,check=True,capture_output=True,timeout=600)
    report=json.loads(run.stdout)
    assert report["profile"]=="bounded-stream-transition-reference-only"
    assert report["proof_verified"] is True
    assert report["admitted"] is report["execution_supported"] is report["transport_verified"] is False
    observations=report["observations"]
    assert len(observations)==len(cases)
    for case, got in zip(cases,observations,strict=True):
        unused_reads=[f"b{b:02x}" for b in case.data[case.consumed:]]
        if not case.actual_terminal_read:
            unused_reads.append(case.terminal)
        write_attempts=len(case.output)+int(case.stop=="write_error")
        expected={"state":case.state,"stop":case.stop,"stop_detail":None,"status":"observed",
                  "read_attempts":case.consumed+int(case.actual_terminal_read),
                  "consumed_input_bytes":case.consumed,"write_attempts":write_attempts,
                  "delivered_hex":case.output.hex(),"unused_reads":unused_reads,
                  "unused_writes":case.replies[write_attempts:]}
        for field,want in expected.items():
            assert got[field]==want,(profile,case.name,field,got[field],want)
        if profile=="raw":
            assert all(line["proposed"] is None or line["proposed"]["status"]==255 for line in got["lines"])
        if case.output_error:
            assert write_attempts in (0,1) and not case.output
    return len(observations)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def build(cli,source,directory):
    exe=directory/"stream"
    command=[cli,"build-stream-report",source,"-o",exe]
    built=subprocess.run(command,cwd=directory,check=True,capture_output=True,timeout=1800)
    text=built.stdout.decode()
    summary=SUMMARY.search(text)
    assert summary is not None,text
    counts=list(map(int,summary.groups()))
    assert all(n>0 for n in counts),counts
    completed, failures, _, native, read_errors, write_errors, model_only = counts
    assert native + read_errors + write_errors <= 12, counts
    assert model_only == completed + failures - (native + read_errors + write_errors), counts
    assert "At most 32 line attempts, 16 stored input bytes and 16 output bytes per line" in text,text
    assert "0 empty EOF, 1 partial EOF, 2 overflow, 3 read error, 4 application stop, 5 line limit, 6 write failure" in text,text
    assert "Source status is internal data." in text and "Finite translation validation only" in text,text
    # Verify the generated artifact header and hold its original hash through
    # every controlled invocation. No compiler is needed by these processes.
    original=exe.read_bytes()
    assert original[:6]==b"\x7fELF\x02\x01" and original[16:20]==b"\x02\x00\x3e\x00"
    return command,exe,digest(exe)


def observe(exe,sha,directory,case):
    assert digest(exe)==sha
    with tempfile.TemporaryDirectory(prefix="observe-",dir=directory) as tmp:
        inp_path=Path(tmp)/"input"
        out_path=Path(tmp)/"output"
        inp_path.write_bytes(case.data)
        out_path.write_bytes(b"")
        assert not case.input_error or not case.data
        with inp_path.open("wb" if case.input_error else "rb") as inp, out_path.open("rb" if case.output_error else "wb") as out:
            result=subprocess.run([exe],cwd=directory,stdin=inp,stdout=out,stderr=subprocess.PIPE,
                                  env={"PATH":"","LC_ALL":"C"},timeout=5)
            consumed=inp.tell()
        assert (result.returncode,out_path.read_bytes(),result.stderr,consumed)==(
            STOPS[case.stop],case.output,b"",case.consumed),(case,result,consumed)
    assert digest(exe)==sha,case.name


def no_clobber(command,exe,sha,directory):
    result=subprocess.run(command,cwd=directory,capture_output=True,timeout=5)
    assert result.returncode!=0 and not result.stdout and digest(exe)==sha
    absent=directory/"absent"
    link=directory/"broken-link"
    link.symlink_to(absent)
    result=subprocess.run([*command[:-1],link],cwd=directory,capture_output=True,timeout=5)
    assert result.returncode!=0 and not result.stdout and link.is_symlink() and link.readlink()==absent
    assert not absent.exists()


def rejected_false_contract(cli,root,directory):
    # Use only copied local source and its real imported support module.
    source=root/"examples/stream-report/main.rb"
    (directory/"support.rb").write_bytes((source.parent/"support.rb").read_bytes())
    original=source.read_text(encoding="utf-8")

    # The complex step calls a proved helper. Its countermodel may be
    # inductively abstracted, so fail-closed Unknown is a valid rejection,
    # not a claim that the verifier produced a concrete refutation.
    old="ensures { result.next.count <= 32 }"
    assert original.count(old)==1
    complex_bad=directory/"false_state.rb"
    complex_bad.write_text(original.replace(old,"ensures { result.next.count == 255 }"),encoding="utf-8")
    for action in ("verify-stream-transition", "build-stream-report"):
        denied=directory/"rejected-state"
        args=[cli,action,complex_bad]
        if action=="build-stream-report":
            args.extend(["-o",denied])
        failure=subprocess.run(args,cwd=directory,capture_output=True,timeout=300)
        diagnostic=failure.stderr.lower()
        assert failure.returncode!=0 and not failure.stdout and (b"unknown" in diagnostic or b"refuted" in diagnostic),failure.stderr
        assert not denied.exists() and not denied.is_symlink()
        print(f"PASS complex false state contract denied ({action}; may be inconclusive)")

    # A directly contradictory initializer has a concrete literal result;
    # require actual Refuted in both verify and build and no emitted output.
    old="ensures { result.count == 0 }"
    assert original.count(old)==1
    direct_bad=directory/"false_initializer.rb"
    direct_bad.write_text(original.replace(old,"ensures { result.count == 255 }"),encoding="utf-8")
    for action in ("verify-stream-transition", "build-stream-report"):
        denied=directory/"rejected-initializer"
        args=[cli,action,direct_bad]
        if action=="build-stream-report":
            args.extend(["-o",denied])
        failure=subprocess.run(args,cwd=directory,capture_output=True,timeout=300)
        assert failure.returncode!=0 and not failure.stdout and b"refuted" in failure.stderr.lower(),failure.stderr
        assert not denied.exists() and not denied.is_symlink()
        print(f"PASS directly false initializer refuted ({action})")

def main():
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("usage: python3 check-stream-report-entry.py RABLE_CLI")
    cli=Path(sys.argv[1]).resolve(strict=True)
    root=Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory(prefix="rable-stream-report-entry-") as temporary:
        directory=Path(temporary).resolve()
        assert not directory.is_relative_to(root.parent),"use a temporary directory outside the checkout"
        count=0
        for profile, relative in [("temperature","library/temperature_stream_profile_example.rb"),("raw","examples/stream-report/main.rb")]:
            fixture=root/relative
            rows=fixtures(profile)
            # Independently observe these exact literal schedules before the
            # public build's own checked decode/controlled native gate.
            assert model_check(cli,fixture,profile,rows)==len(rows)
            folder=directory/profile
            folder.mkdir()
            command,exe,sha=build(cli,fixture,folder)
            for row in rows:
                observe(exe,sha,folder,row)
            no_clobber(command,exe,sha,folder)
            count+=len(rows)
            print(f"PASS {profile}: {len(rows)} exact controlled native observations, unchanged ELF {sha}")
        folder=directory/"negative"
        folder.mkdir()
        rejected_false_contract(cli,root,folder)
        print(f"PASS {count} controlled public native observations total; false contract and no-clobber rejected. Partial failures remain model-only.")


if __name__=="__main__":
    main()
