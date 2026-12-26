"""Independent expected traces for closed decoded stream candidates only.

This generator emits source fixture schedules and mathematical observations.
It neither receives nor runs an executable, compiler, address or object.
"""
from dataclasses import dataclass
import sys

sys.dont_write_bytecode = True
from temperature_multiline_reference_cases import Case, cases, oracle, frame, deliver, pack, write_token


@dataclass(frozen=True)
class Fixture:
    profile: str
    case: Case
    accept: bool = True


def one_byte(case):
    replies = []
    for reply in case.writes:
        if isinstance(reply, int) and reply > 0:
            replies.extend([1] * reply)
        else:
            replies.append(reply)
    return Case(case.name, case.data, case.terminal, tuple(replies))


def fixtures():
    base = {case.name: case for case in cases()}
    for name in (
        "cross-line opening and empty EOF",
        "malformed resets continuity before partial EOF",
        "empty EOF bypasses callback",
        "below and later index-three above",
        "distinct malformed, range and count",
        "overlong stops before same-line suffix",
        "read error preserves preceding state",
        "accepted prefix retained, failed report state rolls back",
        "failed terminal diagnostic takes precedence",
        "exact 32-line cap and full read bound",
    ):
        yield Fixture("temperature", one_byte(base[name]))
    for name in ("missing write is inconclusive, no next line", "missing read is inconclusive"):
        yield Fixture("temperature", one_byte(base[name]), False)
    # The independent abstract reference accepts p2 for a long enough
    # suffix; the actual one-byte candidate must reject this unsupported scope.
    yield Fixture("temperature", Case("not a one-byte reply", b"91\n", "eof", (2, *([1] * 11))), False)
    yield Fixture("temperature", base["malformed p0 is not zero progress"], False)

    full = bytes((0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 252, 253, 254, 255))
    yield Fixture("one", Case("zero extent commits without write", b"\n", "eof", ("error",)))
    yield Fixture("one", Case("source status255 and early application stop", b"X\nY\n", "eof", (1, 1)))
    yield Fixture("one", Case("exact empty-line cap with no writes", b"\n" * 33, "eof", ("error",)))
    yield Fixture("one", Case("read error zero extent", b"", "error", ("error",)))
    yield Fixture("eight", Case("eight lanes and full report then partial EOF", b"\n" + full + b"\nA", "eof", (1,) * 17))
    yield Fixture("eight", Case("eight lanes terminal overflow", full + b"Xnext\n", "eof", (1,) * 16))
    for offset in range(16):
        # Prior empty LF commits, then a 16-byte report proposes a distinct
        # next state. Failure at ANY byte offset retains that committed state,
        # but every already accepted byte remains in the output observation.
        for reply, label in ((0, "zero"), ("error", "error")):
            yield Fixture("eight", Case(f"full report {label} at {offset}", b"\n" + full + b"\nnext\n", "eof",
                                         (1,) * offset + (reply, 1)))
    yield Fixture("eight", Case("incomplete after accepted prefix", full + b"\n", "eof", (1,) * 15), False)
    yield Fixture("eight", Case("malformed p2 for one-byte machine", full + b"\n", "eof", (2, *([1] * 14))), False)


def initial(profile):
    if profile == "one":
        return {"count": 0}
    assert profile == "eight"
    return {"count": 0, "signed": -128, "small": -32768, "medium": -2147483648,
            "wide": -9223372036854775808, "mark": 65535, "top": 18446744073709551615, "flag": True}


def generic_oracle(fixture):
    """Independent source-specific transition plus shared framing oracle.

    The generic sources echo only the active report prefix, update a bounded
    count, and in the eight-field fixture alternate signed and boolean lanes.
    The independent result is derived from the previously committed state.
    """
    profile, case = fixture.profile, fixture.case
    state = initial(profile)
    data, terminal, replies = case.data, case.terminal, case.writes
    lines, output = [], b""
    attempts = consumed = write_attempts = 0
    stop, stop_detail = "line_limit", None
    for _ in range(32):
        kind, stored, n, took, ended = frame(data, terminal)
        data = data[took:]
        if ended:
            terminal = "missing"
        attempts += n
        consumed += took
        lo, hi = pack(stored)
        line = {"read": {"kind": kind, "lo": lo, "hi": hi, "used": len(stored),
                         "attempts": n, "consumed": took},
                "proposed": None, "write": None, "committed": False}
        lines.append(line)
        if kind is None:
            stop = "incomplete_read"
            break
        if kind == 2:
            stop = "empty_eof"
            break
        next_state = {**state, "count": min(32, state["count"] + 1)}
        if profile == "eight":
            next_state["signed"] = 127 if state["flag"] else -128
            next_state["flag"] = not state["flag"]
        app_stop = profile == "one" and kind == 0 and stored == b"X"
        line["proposed"] = {"next": next_state, "lo": lo, "hi": hi, "used": len(stored),
                            "status": 255, "stop": app_stop}
        completion, detail, accepted, events, replies = deliver(stored, replies)
        line["write"] = {"completion": completion, "detail": detail, "delivered_hex": accepted.hex(),
                         "events": events}
        write_attempts += len(events)
        output += accepted
        if completion != "complete":
            stop = {"incomplete": "incomplete_write", "malformed": "malformed_write"}.get(completion,completion)
            stop_detail = detail
            break
        state = next_state
        line["committed"] = True
        if kind != 0:
            stop = {1: "partial_eof", 3: "overflow", 4: "read_error"}[kind]
            break
        if app_stop:
            stop = "application_stop"
            break
    unused = [f"b{b:02x}" for b in data]
    if terminal != "missing":
        unused.append(terminal)
    return {"state": state, "stop": stop, "stop_detail": stop_detail, "lines": lines,
            "read_attempts": attempts, "consumed_input_bytes": consumed,
            "write_attempts": write_attempts, "delivered_hex": output.hex(),
            "unused_reads": unused, "unused_writes": [write_token(r) for r in replies]}


SCHEMAS = {
    "temperature": (("low", "I16"), ("high", "I16"), ("streak", "I8")),
    "one": (("count", "U8"),),
    "eight": (("count", "U8"), ("signed", "I8"), ("small", "I16"), ("medium", "I32"),
              ("wide", "I64"), ("mark", "U16"), ("top", "U64"), ("flag", "Bool")),
}


def state_text(state, profile):
    return ",".join(f"{ty}:{str(state[name]).lower()}" for name, ty in SCHEMAS[profile])


def detail_text(detail):
    return "-" if detail is None else f"{detail['requested']},{detail['returned']}"


def rows(obs, profile):
    """Deliberately simple line format; compare all fields, not just status."""
    yield "|".join(map(str, ("S", obs["stop"], detail_text(obs["stop_detail"]),
                            obs["read_attempts"], obs["consumed_input_bytes"], obs["write_attempts"],
                            obs["delivered_hex"], ",".join(obs["unused_reads"]),
                            ",".join(obs["unused_writes"]), state_text(obs["state"], profile))))
    for line in obs["lines"]:
        read = line["read"]
        stored = read["lo"].to_bytes(8, "little") + read["hi"].to_bytes(8, "little")
        yield "|".join(map(str, ("L", "-" if read["kind"] is None else read["kind"],
                                read["lo"], read["hi"], read["used"], read["attempts"], read["consumed"],
                                stored.hex(), str(line["committed"]).lower())))
        p = line["proposed"]
        yield "P|-" if p is None else "|".join(map(str, ("P", state_text(p["next"], profile),
                 p["lo"], p["hi"], p["used"], p["status"], str(p["stop"]).lower())))
        w = line["write"]
        if w is None:
            yield "W|-"
        else:
            yield "|".join(("W", w["completion"], detail_text(w["detail"]), w["delivered_hex"]))
            for e in w["events"]:
                yield "|".join(map(str, ("E", e["offset"], e["requested_hex"], e["reply"], e["accepted_hex"])))


def main():
    count = 0
    for fixture in fixtures():
        profile, case = fixture.profile, fixture.case
        obs = oracle(case) if profile == "temperature" else generic_oracle(fixture)
        if fixture.accept:
            assert all(reply in (1, 0, "error") for reply in case.writes)
            assert obs["stop"] not in ("incomplete_read", "incomplete_write", "malformed_write")
        if case.name.startswith("full report "):
            offset = int(case.name.split()[-1])
            assert obs["state"]["count"] == 1 and obs["state"]["flag"] is False
            assert obs["lines"][-1]["proposed"]["next"]["count"] == 2 and not obs["lines"][-1]["committed"]
            assert len(bytes.fromhex(obs["delivered_hex"])) == offset
        print("|".join(("CASE", profile, case.name, case.data.hex(), case.terminal,
                        ",".join(write_token(r) for r in case.writes), str(fixture.accept).lower())))
        print(*rows(obs, profile), sep="\n")
        print("END")
        count += 1
    assert count == 54, count


if __name__ == "__main__":
    main()
