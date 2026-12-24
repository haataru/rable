"""Independent executable *specification*, not a Rable implementation.

No compiler, allocator or OS file is invoked. Inputs are explicit host reply
schedules. The pilot matches the proposed bounded read loop's observations;
probe/bulk/write-all cases specify later application behavior.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path
import sys


MAX_CAPACITY = 64
BULK_PILOT_MAX = 4096
MAX_CHUNK = 64
MAX_WRITES = 64

# Application-level exit code and one-byte reply, separate from read status.
EOF_VALID = (0, b"V")
EOF_INVALID = (1, b"I")
READ_ERROR = (2, b"E")
TOO_LONG = (4, b"L")
ALLOC_DENIED = (5, b"M")
WRITE_ERROR = 6


def natural(value, maximum, name):
    if type(value) is not int or not 0 <= value <= maximum:
        raise ValueError(f"{name} outside 0..{maximum}")
    return value


def strict_valid(data: bytes) -> bool:
    try:
        data.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return False
    return True


def hex_bytes(value):
    if not isinstance(value, str):
        raise ValueError("expected hex byte string")
    try:
        return bytes.fromhex(value)
    except ValueError as e:
        raise ValueError("malformed hex byte string") from e


def read_response(reply, *, scalar, requested):
    if not isinstance(reply, dict) or len(reply) != 1:
        raise ValueError("read reply must have exactly one event")
    if reply.get("eof") is True:
        return "Eof", b""
    if reply.get("error") is True:
        return "Error", b""
    if scalar:
        if "byte" not in reply:
            raise ValueError("expected scalar byte/EOF/error reply")
        return "Byte", bytes([natural(reply["byte"], 255, "byte")])
    if "bytes" not in reply:
        raise ValueError("expected bulk bytes/EOF/error reply")
    data = hex_bytes(reply["bytes"])
    if not data:
        raise ValueError("empty bulk data must use explicit EOF")
    if len(data) > requested:
        raise ValueError("bulk count exceeds requested")
    return "Bytes", data


def simulate_validator(case):
    mode = case["mode"]
    if mode not in ("pilot", "probe", "bulk", "bulk-pilot"):
        raise ValueError("unknown validator mode")
    cap_limit = BULK_PILOT_MAX if mode == "bulk-pilot" else MAX_CAPACITY
    capacity = natural(case["capacity"], cap_limit, "capacity")
    reserve = case.get("reserve", "allow")
    if reserve not in ("allow", "deny"):
        raise ValueError("invalid reserve reply")
    replies = case.get("replies", [])
    if not isinstance(replies, list):
        raise ValueError("read replies must be a list")
    # The initial bulk pilot requests the entire exact remaining extent.
    # Optional chunking and the N+1 full-buffer probe are later profiles.
    if mode == "bulk-pilot" and "chunk" in case:
        raise ValueError("bulk pilot requests exact remaining, not a chunk")
    chunk = natural(case.get("chunk", 4), MAX_CHUNK, "chunk")
    if mode == "bulk" and chunk == 0:
        raise ValueError("bulk chunk must be positive")

    prefix = bytearray()
    transcript = []
    cursor = 0

    def request(*, scalar, requested):
        nonlocal cursor
        if requested <= 0:
            raise AssertionError("validator must not request zero bytes")
        if cursor == len(replies):
            raise ValueError("missing scheduled read response")
        response, payload = read_response(replies[cursor], scalar=scalar, requested=requested)
        cursor += 1
        if scalar:
            transcript.append({
                "response": response,
                "status": {"Byte": 0, "Eof": 1, "Error": 2}[response],
                "byte": payload[0] if payload else 0,
            })
        elif mode == "bulk-pilot":
            transcript.append({
                "response": "Data" if response == "Bytes" else response,
                "status": {"Bytes": 0, "Eof": 1, "Error": 2}[response],
                "requested": requested, "transferred": len(payload),
                "bytes_hex": payload.hex(),
                "prefix_hex_after": prefix.hex() + payload.hex(),
            })
        else:
            transcript.append({
                "response": response, "requested": requested,
                "count": -10 if response == "Error" else len(payload),
                "bytes_hex": payload.hex(),
            })
        return response, payload

    # Capacity zero is the empty sentinel, and requires no host allocation.
    reserve_requests = int(capacity > 0)
    if capacity > 0 and reserve == "deny":
        reason = "AllocationDenied"
    else:
        reason = None
        while len(prefix) < capacity:
            scalar = mode not in ("bulk", "bulk-pilot")
            if mode == "bulk-pilot":
                requested = capacity - len(prefix)
            else:
                requested = 1 if scalar else min(chunk, capacity - len(prefix))
            response, payload = request(scalar=scalar, requested=requested)
            if response == "Eof":
                reason = "Eof"
                break
            if response == "Error":
                reason = "ReadError"
                break
            prefix.extend(payload)
        if reason is None:
            # Pilot stops at N exactly, and cannot distinguish more data
            # from EOF. Future modes probe a separate scalar, never write
            # into the initialized buffer's nonexistent spare capacity.
            if mode in ("pilot", "bulk-pilot"):
                reason = "BoundReached"
            else:
                response, _ = request(scalar=True, requested=1)
                reason = {"Byte": "TooLong", "Eof": "Eof", "Error": "ReadError"}[response]

    assert len(prefix) <= capacity
    assert cursor <= capacity + int(mode in ("probe", "bulk"))
    # UTF-8 is meaningful as a complete stream classification only on EOF.
    # This annotation is independent reference evidence, not a pilot proof.
    valid = strict_valid(prefix) if reason == "Eof" else None
    status, reply = None, b""
    write_attempts = 0
    write_response = None
    if mode in ("probe", "bulk"):
        if reason == "Eof":
            status, reply = EOF_VALID if valid else EOF_INVALID
        elif reason == "ReadError":
            status, reply = READ_ERROR
        elif reason == "TooLong":
            status, reply = TOO_LONG
        elif reason == "AllocationDenied":
            status, reply = ALLOC_DENIED
        else:
            raise AssertionError(reason)
        # One scalar reply after consuming/releasing the input owner. No
        # implicit retries, even for an interruption or a zero-byte write.
        write_attempts = 1
        write_response = case.get("write", "ok")
        if write_response not in ("ok", "zero", "error"):
            raise ValueError("invalid one-byte write reply")
        if write_response != "ok":
            status, reply = WRITE_ERROR, b""
    elif "write" in case:
        raise ValueError("pilot has no output operation")

    observation = {
        "reason": reason,
        "prefix_hex": prefix.hex(),
        "utf8_at_eof": valid,
        "read_attempts": cursor,
        "reserve_requests": reserve_requests,
        "write_attempts": write_attempts,
        "write_response": write_response,
        "exit": status,
        "output_hex": reply.hex(),
        "unused_read_responses": len(replies) - cursor,
        "read_transcript": transcript,
        "owner_released": True,
    }
    if mode == "bulk-pilot":
        observation.update(full_return=len(prefix), native_exit_byte=len(prefix) & 255)
    return observation


def simulate_write_all(case):
    """Proposed future bulk-output API, never a current pilot operation."""
    payload = hex_bytes(case["data_hex"])
    natural(len(payload), MAX_CAPACITY, "payload length")
    budget = natural(case["budget"], MAX_WRITES, "write budget")
    replies = case.get("replies", [])
    if not isinstance(replies, list):
        raise ValueError("write replies must be a list")
    prefix = bytearray()
    cursor = 0
    reason = "Complete"
    while len(prefix) != len(payload):
        if cursor == budget:
            reason = "BudgetExhausted"
            break
        if cursor == len(replies):
            raise ValueError("missing scheduled write response")
        remaining = len(payload) - len(prefix)
        response = replies[cursor]
        cursor += 1
        if response == "error":
            reason = "WriteError"
            break
        if type(response) is not int or not 0 <= response <= remaining:
            raise ValueError("write count exceeds requested")
        if response == 0:
            reason = "NoProgress"
            break
        prefix.extend(payload[len(prefix):len(prefix) + response])
    return {
        "reason": reason,
        "written": len(prefix),
        "output_hex": prefix.hex(),
        "write_attempts": cursor,
        "unused_write_responses": len(replies) - cursor,
    }


def simulate(case):
    return simulate_write_all(case) if case["mode"] == "write-all" else simulate_validator(case)


def check_cases(cases):
    for case in cases:
        name = case["name"]
        if "expected_error" in case:
            try:
                simulate(case)
            except ValueError as error:
                assert str(error) == case["expected_error"], (name, error)
            else:
                raise AssertionError(f"{name}: accepted impossible schedule")
        else:
            actual = simulate(case)
            for key, value in case["expect"].items():
                assert actual[key] == value, (name, key, value, actual[key])
    return len(cases)


def exhaustive_small_pilot():
    events = [{"byte": byte} for byte in (0, 65, 194, 128, 255)] + [
        {"eof": True}, {"error": True},
    ]
    tested = 0
    for capacity in range(4):
        for schedule in itertools.product(events, repeat=capacity + 1):
            for reserve in ("deny", "allow"):
                actual = simulate_validator({
                    "mode": "pilot", "capacity": capacity,
                    "replies": list(schedule), "reserve": reserve,
                })
                # Construct the expected accepted prefix by splitting at
                # the first non-byte reply in the first N requests.
                prefix = []
                first_stop = next((i for i, event in enumerate(schedule[:capacity])
                                   if "byte" not in event), capacity)
                if reserve == "deny" and capacity:
                    reason, reads = "AllocationDenied", 0
                else:
                    prefix = [event["byte"] for event in schedule[:first_stop]]
                    if first_stop == capacity:
                        reason, reads = "BoundReached", capacity
                    else:
                        reason = "Eof" if "eof" in schedule[first_stop] else "ReadError"
                        reads = first_stop + 1
                assert (actual["reason"], actual["prefix_hex"], actual["read_attempts"]) == (
                    reason, bytes(prefix).hex(), reads
                )
                assert actual["write_attempts"] == 0 and actual["owner_released"]
                assert all(event["byte"] == 0 for event in actual["read_transcript"]
                           if event["status"] != 0)
                tested += 1
    return tested


def all_two_byte_probe_cases():
    # Probe mode must distinguish an exactly full two-byte EOF instance from
    # a truncated prefix. Check every possible pair, not a sampled alphabet.
    count = 0
    for first in range(256):
        for second in range(256):
            data = bytes([first, second])
            actual = simulate_validator({
                "mode": "probe", "capacity": 2,
                "replies": [{"byte": first}, {"byte": second}, {"eof": True}],
            })
            try:
                data.decode("utf-8")
                expected_exit, expected_output = 0, "56"
            except UnicodeDecodeError:
                expected_exit, expected_output = 1, "49"
            assert (actual["exit"], actual["output_hex"], actual["read_attempts"]) == (
                expected_exit, expected_output, 3,
            )
            assert actual["prefix_hex"] == data.hex() and actual["owner_released"]
            count += 1
    return count


def exhaustive_small_bulk_pilot():
    def schedules(remaining):
        # A terminal response or every positive short/full count, with two
        # deliberately different byte patterns, followed by another reply.
        if remaining == 0:
            yield [{"bytes": "ff"}], b"", "BoundReached", 0
            return
        yield [{"eof": True}, {"bytes": "ff"}], b"", "Eof", 1
        yield [{"error": True}, {"bytes": "ff"}], b"", "ReadError", 1
        for count in range(1, remaining + 1):
            for chunk in (bytes(range(count)), b"\xff" * count):
                for rest, prefix, reason, attempts in schedules(remaining - count):
                    yield [{"bytes": chunk.hex()}] + rest, chunk + prefix, reason, attempts + 1

    tested = 0
    for capacity in range(5):
        for schedule, expected_prefix, reason, requests in schedules(capacity):
            actual = simulate_validator({
                "mode": "bulk-pilot", "capacity": capacity, "replies": schedule,
            })
            assert (actual["reason"], actual["prefix_hex"], actual["read_attempts"]) == (
                reason, expected_prefix.hex(), requests
            )
            assert actual["full_return"] == len(expected_prefix)
            assert actual["unused_read_responses"] == len(schedule) - requests
            assert actual["write_attempts"] == 0 and actual["owner_released"]
            # Independently fold each acknowledged actual count into the
            # expected exact initialized prefix. The next request must be
            # the remaining extent, not the original capacity.
            folded = b""
            for event in actual["read_transcript"]:
                assert event["requested"] == capacity - len(folded)
                data = bytes.fromhex(event["bytes_hex"])
                assert event["transferred"] == len(data)
                if data:
                    assert event["status"] == 0
                else:
                    assert event["status"] in (1, 2)
                folded += data
                assert event["prefix_hex_after"] == folded.hex()
            assert folded == expected_prefix
            tested += 1
    return tested


def bulk_full_width_boundary():
    for length in (257, 4096):
        data = (bytes(range(256)) * 16)[:length]
        replies = [{"bytes": data.hex()}]
        replies.append({"eof": True} if length < 4096 else {"bytes": "41"})
        obs = simulate_validator({"mode": "bulk-pilot", "capacity": 4096, "replies": replies})
        assert obs["full_return"] == length
        assert obs["native_exit_byte"] == length & 255
        assert obs["prefix_hex"] == data.hex()
        assert obs["reason"] == ("Eof" if length < 4096 else "BoundReached")
        assert obs["read_attempts"] == (2 if length < 4096 else 1)
    return 2


if __name__ == "__main__":
    directory = Path(__file__).parent
    if len(sys.argv) > 1:
        files = [Path(sys.argv[1])]
    else:
        files = [directory / "cases.json", directory / "bulk-pilot-cases.json"]
    count = sum(check_cases(json.loads(file.read_text(encoding="utf-8"))) for file in files)
    pilot = exhaustive_small_pilot()
    probe = all_two_byte_probe_cases()
    bulk = exhaustive_small_bulk_pilot()
    full = bulk_full_width_boundary()
    print(f"Specification oracle only: {count} named cases, {pilot} scheduled pilot cases, "
          f"{probe} two-byte probe cases, {bulk} short-transfer bulk-pilot schedules, "
          f"{full} full-width boundary cases passed.")
