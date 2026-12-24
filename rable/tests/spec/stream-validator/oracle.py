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
    if mode not in ("pilot", "probe", "bulk"):
        raise ValueError("unknown validator mode")
    capacity = natural(case["capacity"], MAX_CAPACITY, "capacity")
    reserve = case.get("reserve", "allow")
    if reserve not in ("allow", "deny"):
        raise ValueError("invalid reserve reply")
    replies = case.get("replies", [])
    if not isinstance(replies, list):
        raise ValueError("read replies must be a list")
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
            scalar = mode != "bulk"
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
            if mode == "pilot":
                reason = "BoundReached"
            else:
                response, _ = request(scalar=True, requested=1)
                reason = {"Byte": "TooLong", "Eof": "Eof", "Error": "ReadError"}[response]

    assert len(prefix) <= capacity
    assert cursor <= capacity + int(mode != "pilot")
    # UTF-8 is meaningful as a complete stream classification only on EOF.
    # This annotation is independent reference evidence, not a pilot proof.
    valid = strict_valid(prefix) if reason == "Eof" else None
    status, reply = None, b""
    write_attempts = 0
    write_response = None
    if mode != "pilot":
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

    return {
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


if __name__ == "__main__":
    case_file = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("cases.json")
    cases = json.loads(case_file.read_text(encoding="utf-8"))
    count = check_cases(cases)
    pilot = exhaustive_small_pilot()
    probe = all_two_byte_probe_cases()
    print(f"Specification oracle only: {count} named cases, {pilot} scheduled pilot cases, "
          f"{probe} two-byte probe cases passed.")
