"""Independent finite temperature-stream oracle (supplied replies only)."""
from dataclasses import dataclass
import sys

sys.dont_write_bytecode = True
from temperature_stream_step_cases import expected as step, streak


@dataclass(frozen=True)
class Case:
    name: str
    data: bytes
    terminal: str  # eof/error/missing: one reply after data, or no reply
    writes: tuple  # positive prefix counts, zero progress, or 'error'


def cases():
    return [
        Case("cross-line opening and empty EOF", b"91\n92\n93\n70\n", "eof", (13, 13, 13, 13, 1)),
        Case("malformed resets continuity before partial EOF", b"91\nbad\n92\n93", "eof", (13, 10, 13, 13)),
        Case("empty EOF bypasses callback", b"", "eof", (1,)),
        Case("empty LF is a complete line", b"\n", "eof", (13,)),
        Case("below and later index-three above", b"19\n18\n80\n70 70 91 92", "eof", (13, 13, 13, 13)),
        Case("distinct malformed, range and count", b"bad\n32768\n1 2 3 4 5\n", "eof", (10, 13, 14)),
        Case("overlong stops before same-line suffix", b"91\n92" + b" " * 15 + b"\n93\n", "eof", (13, 14, 1)),
        Case("read error preserves preceding state", b"91\n92", "error", (13, 11, 1)),
        Case("read error before any data", b"", "error", (11,)),
        Case("accepted prefix retained, failed report state rolls back", b"91\n92\n93\n", "eof", (13, 4, "error", 1)),
        Case("zero progress terminates", b"91\n92\n", "eof", (13, 0, 1)),
        Case("short write requests exact suffix", b"91\n92\n", "eof", (1, 5, 7, 3, 10)),
        Case("missing write is inconclusive, no next line", b"91\n92\n93\n", "eof", (13, 4)),
        Case("malformed write count is unconsumed", b"91\n92\n93\n", "eof", (13, 4, 10, 1)),
        Case("malformed p0 is not zero progress", b"91\n", "eof", ("p0", 1)),
        Case("failed terminal diagnostic takes precedence", b"91\n92", "error", (13, 3, "error", 1)),
        Case("missing read is inconclusive", b"91\n92", "missing", (13, 1)),
        Case("missing first read is inconclusive", b"", "missing", (1,)),
        # All 32 stored prefixes are full, including a real LF at byte 17.
        # The 33rd line and EOF, plus one output reply, must remain untouched.
        Case("exact 32-line cap and full read bound", (b"91" + b" " * 14 + b"\n") * 32 + b"70\n", "eof", (1,) * (32 * 13 + 1)),
        Case("exact cap before EOF", b"70\n" * 32, "eof", (13,) * 32),
    ]


def state(history):
    return {"low": 20, "high": 80, "streak": streak(history)}

def write_token(reply):
    return "zero" if reply == 0 else f"p{reply}" if isinstance(reply, int) else reply

def pack(data):
    padded = data.ljust(16, b"\0")
    assert len(padded) == 16
    return [int.from_bytes(padded[:8], "little"), int.from_bytes(padded[8:], "little")]


def frame(data, terminal):
    """Slice at the first delimiter or bounded overflow; no incremental reader."""
    lf = data.find(b"\n", 0, 17)
    if lf >= 0:
        return 0, data[:lf], lf + 1, lf + 1, False
    if len(data) >= 17:
        return 3, data[:16], 17, 17, False
    if terminal == "missing":
        return None, data, len(data), len(data), False
    assert terminal in ("eof", "error")
    kind = (1 if data else 2) if terminal == "eof" else 4
    return kind, data, len(data) + 1, len(data), True


def deliver(target, replies):
    """Independent prefix-count oracle: count only completed legal replies."""
    delivered = 0
    events = []
    completion, detail = "complete", None
    for reply in replies:
        if delivered == len(target):
            break
        suffix = target[delivered:]
        if reply == "p0" or (isinstance(reply, int) and reply > len(suffix)):
            completion = "malformed"
            detail = {"requested": len(suffix), "returned": 0 if reply == "p0" else reply}
            break
        n = reply if isinstance(reply, int) else 0
        assert n >= 0 and reply != "missing"
        events.append({"offset": delivered, "requested_hex": suffix.hex(),
                       "reply": write_token(reply), "accepted_hex": suffix[:n].hex()})
        delivered += n
        if reply == "error":
            completion = "write_error"
            break
        if reply == 0:
            completion = "zero_progress"
            break
    else:
        if delivered != len(target):
            completion = "incomplete"
    return completion, detail, target[:delivered], events, replies[len(events):]


def oracle(case):
    history = []  # retain actual accepted measurements, not tracker transitions
    data, terminal, replies = case.data, case.terminal, case.writes
    lines, output = [], b""
    read_attempts = consumed = write_attempts = 0
    stop, stop_detail = "line_limit", None
    for _ in range(32):
        kind, stored, attempts, took, consumed_terminal = frame(data, terminal)
        data = data[took:]
        if consumed_terminal:
            terminal = "missing"
        read_attempts += attempts
        consumed += took
        read = {"kind": kind, "lo": pack(stored)[0], "hi": pack(stored)[1],
                "used": len(stored), "attempts": attempts, "consumed": took}
        event = {"read": read, "proposed": None, "write": None, "committed": False}
        lines.append(event)
        if kind is None:
            stop = "incomplete_read"
            break
        if kind == 2:
            stop = "empty_eof"
            break
        proposed, status, report = step(history, stored, kind)
        lo, hi = pack(report)
        event["proposed"] = {"next": state(proposed), "status": status,
                             "stop": kind != 0, "lo": lo, "hi": hi, "used": len(report)}
        completion, detail, written, writes, replies = deliver(report, replies)
        write_attempts += len(writes)
        event["write"] = {"completion": completion, "detail": detail, "delivered_hex": written.hex(), "events": writes}
        output += written
        if completion != "complete":
            stop = {"incomplete": "incomplete_write", "malformed": "malformed_write"}.get(completion, completion)
            stop_detail = detail
            break
        history = proposed
        event["committed"] = True
        if kind != 0:
            stop = {1: "partial_eof", 3: "overflow", 4: "read_error"}[kind]
            break
    unused_reads = [f"b{b:02x}" for b in data]
    if terminal != "missing":
        unused_reads.append(terminal)
    return {"state": state(history), "stop": stop, "stop_detail": stop_detail, "lines": lines,
            "status": "inconclusive" if stop in ("incomplete_read", "incomplete_write", "malformed_write", "invalid_extent") else "observed",
            "read_attempts": read_attempts, "consumed_input_bytes": consumed,
            "write_attempts": write_attempts, "delivered_hex": output.hex(),
            "unused_reads": unused_reads, "unused_writes": [write_token(r) for r in replies]}


def self_test():
    """Literal distinguishing outcomes prevent a mistaken framing oracle."""
    observations = {case.name: oracle(case) for case in cases()}
    a = observations["cross-line opening and empty EOF"]
    assert a["stop"] == "empty_eof" and a["state"] == state([])
    assert bytes.fromhex(a["delivered_hex"]) == b"no new alarm\nopen above 0\nno new alarm\nno new alarm\n"
    assert a["lines"][-1]["proposed"] is None and a["lines"][-1]["write"] is None
    a = observations["malformed resets continuity before partial EOF"]
    assert a["stop"] == "partial_eof" and a["state"] == state([91,92])
    assert bytes.fromhex(a["delivered_hex"]) == b"no new alarm\nmalformed\nno new alarm\nopen above 0\n"
    a = observations["below and later index-three above"]
    assert a["lines"][-1]["proposed"]["status"] == 8
    a = observations["overlong stops before same-line suffix"]
    assert a["stop"] == "overflow" and a["unused_reads"] == ["b0a", "b39", "b33", "b0a", "eof"] and a["state"] == state([91])
    a = observations["accepted prefix retained, failed report state rolls back"]
    assert a["stop"] == "write_error" and a["state"] == state([91])
    assert bytes.fromhex(a["delivered_hex"]) == b"no new alarm\nopen"
    assert a["lines"][-1]["proposed"]["next"] == state([91,92]) and not a["lines"][-1]["committed"]
    a = observations["malformed write count is unconsumed"]
    assert a["stop"] == "malformed_write" and a["unused_writes"] == ["p10","p1"]
    a = observations["malformed p0 is not zero progress"]
    assert a["stop"] == "malformed_write" and a["stop_detail"] == {"requested": 13, "returned": 0}
    assert a["write_attempts"] == 0 and a["unused_writes"] == ["p0","p1"]
    a = observations["failed terminal diagnostic takes precedence"]
    assert a["stop"] == "write_error" and a["lines"][-1]["read"]["kind"] == 4
    assert bytes.fromhex(a["delivered_hex"]) == b"no new alarm\nrea"
    a = observations["exact 32-line cap and full read bound"]
    assert a["stop"] == "line_limit" and len(a["lines"]) == 32 and a["read_attempts"] == 544
    assert a["unused_reads"] == ["b37", "b30", "b0a", "eof"] and a["unused_writes"] == ["p1"]
    a = observations["exact cap before EOF"]
    assert a["stop"] == "line_limit" and a["unused_reads"] == ["eof"]


if __name__ == "__main__":
    self_test()
    print(f"PASS: {len(cases())} independent supplied schedule expectations")
