"""Independent application oracle, not admitted Rable source or native ABI.

Uses only synthetic response schedules and temporary files it creates itself.
There is no command-line option to open an arbitrary path.
"""
from pathlib import Path
import itertools
import os
import stat
import tempfile


MAX_PATH = 4095
MAX_LIMIT = 4096
EXIT = {
    "Valid": 0, "InvalidUtf8": 1, "ReadError": 2, "OpenError": 3,
    "TooLong": 4, "AllocationDenied": 5, "InvalidPath": 6, "CloseError": 7,
}


def valid_path(path):
    if not isinstance(path, bytes):
        raise ValueError("path must be bytes")
    if not 1 <= len(path) <= MAX_PATH or b"\0" in path:
        return False
    try:
        path.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return False
    return True


def valid_utf8(data):
    try:
        data.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return False
    return True


class Host:
    """Abstract one-reader capability; no published native token format."""
    def __init__(self):
        self.live = None
        self.next_id = 1
        self.events = []

    def open(self, path):
        if self.live is not None:
            raise ValueError("file owner already live")
        opened = self.open_impl(path)
        self.events.append(("open", path.hex(), opened))
        if not opened:
            return None
        self.live = self.next_id
        self.next_id += 1
        return self.live

    def read(self, token, requested):
        if self.live is None or token != self.live:
            raise ValueError("invalid or retired file capability")
        if type(requested) is not int or not 1 <= requested <= MAX_LIMIT:
            raise ValueError("invalid positive read request")
        data = self.read_impl(requested)
        if data is not None and (not isinstance(data, bytes) or len(data) > requested):
            raise ValueError("impossible host transfer count")
        self.events.append(("read", requested, None if data is None else data.hex()))
        return data

    def close(self, token):
        if self.live is None or token != self.live:
            raise ValueError("invalid or retired file capability")
        # Ordinary host close error still retires this capability.
        self.live = None
        closed = self.close_impl()
        self.events.append(("close", closed))
        return closed


class ScheduledHost(Host):
    def __init__(self, replies=(), opened=True, closed=True):
        super().__init__()
        self.replies = list(replies)
        self.opened = opened
        self.closed = closed
        self.consumed = 0

    def open_impl(self, path):
        return self.opened

    def read_impl(self, requested):
        if self.consumed == len(self.replies):
            raise ValueError("missing scheduled read response")
        reply = self.replies[self.consumed]
        self.consumed += 1
        # None is ordinary host error; empty bytes are EOF on a positive
        # request. Positive bytes appended exactly by the application.
        return reply

    def close_impl(self):
        return self.closed


class ScratchFileHost(Host):
    """Reference adapter, not native Rable. Only its owned scratch tree."""
    def __init__(self, scratch, chunk_limit):
        super().__init__()
        self.scratch = scratch
        self.chunk_limit = chunk_limit
        self.file = None
        self.position_at_close = None

    def open_impl(self, path):
        candidate = Path(os.fsdecode(path))
        # Deliberately limit this test adapter to direct children it owns.
        # This is test scope, not a Rable confinement guarantee.
        if candidate.parent != self.scratch:
            raise ValueError("oracle must use a direct scratch child")
        try:
            if not stat.S_ISREG(candidate.lstat().st_mode):
                return False
            self.file = candidate.open("rb", buffering=0)
            if not stat.S_ISREG(os.fstat(self.file.fileno()).st_mode):
                self.file.close()
                self.file = None
                return False
        except OSError:
            if self.file is not None:
                self.file.close()
                self.file = None
            return False
        return True

    def read_impl(self, requested):
        try:
            # Artificial cap in the reference adapter to test partition
            # independence using real temporary-file bytes.
            return self.file.read(min(requested, self.chunk_limit))
        except OSError:
            return None

    def close_impl(self):
        file, self.file = self.file, None
        try:
            self.position_at_close = file.tell()
        except OSError:
            # Not a meaningful observation for this regular-file fixture.
            file.close()
            raise
        try:
            file.close()
        except OSError:
            return False
        return True


def validate(path, limit, host, reserve_main=True, reserve_probe=True):
    """Model application result, exact data/cleanup, and effect sequence."""
    if type(limit) is not int or not 0 <= limit <= MAX_LIMIT:
        raise ValueError("limit outside proposed profile")
    prefix = b""
    discarded_probe = None
    opened = False
    close_ok = None
    classified_utf8 = None
    allocations = []
    released = []
    read_trace = []
    reason = "InvalidPath"

    if valid_path(path):
        token = host.open(path)
        if token is None:
            reason = "OpenError"
        else:
            opened = True
            main_ready = limit == 0 or reserve_main
            # N=0 uses sentinel: no positive main reservation request.
            if limit:
                allocations.append(("main", limit, main_ready))
            if main_ready:
                allocations.append(("probe", 1, reserve_probe))
            if not main_ready or not reserve_probe:
                reason = "AllocationDenied"
            else:
                reason = "Reading"

                # Dynamic loop is exact remaining request; no append
                # into capacity until that many bytes have been returned.
                while len(prefix) < limit:
                    requested = limit - len(prefix)
                    data = host.read(token, requested)
                    if data is None:
                        reason = "ReadError"
                    elif not data:
                        reason = "Eof"
                    else:
                        prefix += data
                    read_trace.append(("data", requested, data, prefix))
                    if reason != "Reading":
                        break

                if reason == "Reading":
                    assert len(prefix) == limit
                    data = host.read(token, 1)
                    if data is None:
                        reason = "ReadError"
                    elif not data:
                        reason = "Eof"
                    else:
                        discarded_probe = data
                        reason = "TooLong"
                    read_trace.append(("probe", 1, data, prefix))

                if reason == "Eof":
                    classified_utf8 = valid_utf8(prefix)
                    reason = "Valid" if classified_utf8 else "InvalidUtf8"

            # One close even on allocation failure, EOF, oversize or read
            # failure. Releasing both buffer identities is mandatory on
            # every branch, including failed reservation/empty sentinel.
            close_ok = host.close(token)
            if main_ready:
                released.append("probe")
            released.append("main")
    assert host.live is None
    assert len(prefix) <= limit
    assert len(read_trace) <= limit + 1
    assert (classified_utf8 is not None) == (reason in ("Valid", "InvalidUtf8"))
    final = "CloseError" if close_ok is False else reason
    return {
        "reason": final,
        "primary": reason,
        "exit": EXIT[final],
        "prefix": prefix,
        "probe": discarded_probe,
        "utf8_at_eof": classified_utf8,
        "read_trace": read_trace,
        "read_attempts": len(read_trace),
        "allocations": allocations,
        "released": released,
        "opened": opened,
        "close_ok": close_ok,
        "events": host.events,
        "output": b"",
    }


def assert_case(name, path, limit, host, expected, **kwargs):
    observed = validate(path, limit, host, **kwargs)
    for key, value in expected.items():
        assert observed[key] == value, (name, key, value, observed[key])
    assert observed["events"] == host.events
    kinds = [event[0] for event in host.events]
    assert kinds.count("open") <= 1
    assert kinds.count("read") == observed["read_attempts"]
    assert kinds.count("close") == int(observed["opened"])
    if observed["opened"]:
        assert kinds[0] == "open" and kinds[-1] == "close"
        assert observed["released"][-1] == "main"
    else:
        assert observed["released"] == [] and observed["allocations"] == []
    assert observed["output"] == b"" and host.live is None
    return observed


def named_cases():
    path = b"scratch-data"
    count = 0

    def case(name, limit, replies, expected, **options):
        nonlocal count
        host = ScheduledHost(replies, opened=options.pop("opened", True),
                             closed=options.pop("closed", True))
        assert_case(name, path, limit, host, expected, **options)
        count += 1

    for bad_path in (b"", b"x\0y", b"\xff", b"x" * (MAX_PATH + 1)):
        assert_case("path validation", bad_path, 4, ScheduledHost(),
                    {"reason": "InvalidPath", "events": [], "exit": 6})
        count += 1
    assert_case("path boundary", b"x" * MAX_PATH, 1,
                ScheduledHost(opened=False),
                {"reason": "OpenError", "opened": False, "exit": 3})
    count += 1

    case("missing or refused open", 4, (), {"reason": "OpenError", "events": [
        ("open", path.hex(), False)], "exit": 3}, opened=False)
    case("main reserve denial", 4, (), {"reason": "AllocationDenied", "read_attempts": 0,
         "allocations": [("main", 4, False)], "released": ["main"], "close_ok": True},
         reserve_main=False)
    case("probe reserve denial", 4, (), {"reason": "AllocationDenied", "read_attempts": 0,
         "allocations": [("main", 4, True), ("probe", 1, False)],
         "released": ["probe", "main"], "close_ok": True}, reserve_probe=False)
    case("empty bound EOF", 0, (b"",), {"reason": "Valid", "read_attempts": 1,
         "allocations": [("probe", 1, True)], "prefix": b"", "utf8_at_eof": True},
         reserve_main=False)
    case("empty bound overflow", 0, (b"x", b"unread"), {"reason": "TooLong",
         "read_attempts": 1, "probe": b"x", "prefix": b"", "utf8_at_eof": None})
    case("empty bound error", 0, (None,), {"reason": "ReadError", "read_attempts": 1,
         "prefix": b"", "utf8_at_eof": None})
    case("empty bound probe denial", 0, (), {"reason": "AllocationDenied",
         "allocations": [("probe", 1, False)], "released": ["probe", "main"],
         "read_attempts": 0}, reserve_probe=False)
    case("empty file", 4, (b"",), {"reason": "Valid", "prefix": b"", "read_attempts": 1})
    case("split scalar", 8, (b"A\xe2", b"\x82", b"\xac\xf0", b"\x9f\x98", b"\x80", b""),
         {"reason": "Valid", "prefix": b"A\xe2\x82\xac\xf0\x9f\x98\x80",
          "read_attempts": 6, "utf8_at_eof": True})
    case("exact malformed", 2, (b"\xe2", b"\x82", b""),
         {"reason": "InvalidUtf8", "prefix": b"\xe2\x82", "read_attempts": 3,
          "utf8_at_eof": False})
    case("short malformed", 8, (b"\xc0\x80", b""), {"reason": "InvalidUtf8",
         "prefix": b"\xc0\x80", "utf8_at_eof": False})
    case("encoded surrogate", 3, (b"\xed", b"\xa0\x80", b""), {
        "reason": "InvalidUtf8", "prefix": b"\xed\xa0\x80", "read_attempts": 3,
        "utf8_at_eof": False})
    case("out-of-range scalar", 4, (b"\xf4\x90", b"\x80\x80", b""), {
        "reason": "InvalidUtf8", "prefix": b"\xf4\x90\x80\x80", "read_attempts": 3,
        "utf8_at_eof": False})
    case("embedded zero in file data", 3, (b"A\0B", b""), {
        "reason": "Valid", "prefix": b"A\0B", "utf8_at_eof": True})
    case("incomplete scalar and I/O error", 8, (b"\xe2", b"\x82", None),
         {"reason": "ReadError", "prefix": b"\xe2\x82", "read_attempts": 3,
          "utf8_at_eof": None})
    case("malformed prefix and oversize", 2, (b"\xff\xff", b"a", b"unread"),
         {"reason": "TooLong", "prefix": b"\xff\xff", "probe": b"a",
          "read_attempts": 2, "utf8_at_eof": None})
    case("exact count and probe error", 3, (b"abc", None),
         {"reason": "ReadError", "prefix": b"abc", "read_attempts": 2})
    case("close after success", 4, (b"a", b""), {"reason": "CloseError",
         "primary": "Valid", "exit": 7, "close_ok": False}, closed=False)
    case("close after read error", 4, (b"a", None), {"reason": "CloseError",
         "primary": "ReadError", "prefix": b"a", "exit": 7}, closed=False)
    case("close after allocation denial", 4, (), {"reason": "CloseError",
         "primary": "AllocationDenied", "read_attempts": 0, "exit": 7},
         reserve_main=False, closed=False)
    case("maximum exact valid", MAX_LIMIT, (b"x" * MAX_LIMIT, b""),
         {"reason": "Valid", "prefix": b"x" * MAX_LIMIT, "read_attempts": 2})
    case("maximum oversize", MAX_LIMIT, (b"x" * MAX_LIMIT, b"y", b"unread"),
         {"reason": "TooLong", "prefix": b"x" * MAX_LIMIT, "probe": b"y",
          "read_attempts": 2})
    return count


def partitions(data):
    if not data:
        yield []
        return
    for first in range(1, len(data) + 1):
        for rest in partitions(data[first:]):
            yield [data[:first]] + rest


def exhaustive_short_schedules():
    # Independently derive terminal classification and byte prefix from
    # concatenated data, then vary partition count, terminator and close.
    count = 0
    alphabet = (0, 65, 0xC2, 0x80, 0xFF)
    for size in range(4):
        for values in itertools.product(alphabet, repeat=size):
            data = bytes(values)
            for limit in range(4):
                prefix = data[:limit]
                for chunks in partitions(prefix):
                    excess = len(data) > limit
                    terminal = data[limit:limit+1] if excess else b""
                    for reply in (terminal, None):
                        for closed in (True, False):
                            host = ScheduledHost(chunks + [reply], closed=closed)
                            primary = ("ReadError" if reply is None else "TooLong" if excess
                                       else "Valid" if valid_utf8(prefix) else "InvalidUtf8")
                            expected = "CloseError" if not closed else primary
                            observation = assert_case("short partition", b"scratch", limit, host, {
                                "reason": expected, "primary": primary, "prefix": prefix,
                                "read_attempts": len(chunks) + 1,
                            })
                            folded = b""
                            for kind, requested, response, after in observation["read_trace"]:
                                if kind == "probe":
                                    assert len(folded) == limit and requested == 1
                                else:
                                    assert requested == limit - len(folded)
                                    if response:
                                        folded += response
                                assert after == folded
                            assert folded == prefix
                            count += 1
    return count


def invalid_lifecycle():
    count = 0

    def rejects(operation, expected):
        nonlocal count
        try:
            operation()
        except ValueError as error:
            assert str(error) == expected, error
        else:
            raise AssertionError("accepted invalid lifecycle/schedule")
        count += 1

    host = ScheduledHost([b"a", b""])
    first = host.open(b"scratch")
    rejects(lambda: host.open(b"scratch"), "file owner already live")
    rejects(lambda: host.read(first, 0), "invalid positive read request")
    assert host.close(first)
    rejects(lambda: host.close(first), "invalid or retired file capability")
    rejects(lambda: host.read(first, 1), "invalid or retired file capability")
    second = host.open(b"scratch")
    assert first != second
    rejects(lambda: host.read(first, 1), "invalid or retired file capability")
    assert host.close(second)
    host = ScheduledHost(closed=False)
    token = host.open(b"scratch")
    assert not host.close(token)
    rejects(lambda: host.close(token), "invalid or retired file capability")
    host = ScheduledHost([b"abc"])
    token = host.open(b"scratch")
    rejects(lambda: host.read(token, 2), "impossible host transfer count")
    assert host.close(token)
    host = ScheduledHost()
    token = host.open(b"scratch")
    rejects(lambda: host.read(token, 1), "missing scheduled read response")
    assert host.close(token)
    rejects(lambda: validate(b"scratch", MAX_LIMIT + 1, ScheduledHost()),
            "limit outside proposed profile")
    return count


def scratch_files():
    count = 0
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory).resolve()
        path = scratch / "sample.txt"
        for data in (b"", b"a", b"\x00", b"\xff", b"\xe2\x82",
                     b"A\xe2\x82\xac\xf0\x9f\x98\x80", b"x" * MAX_LIMIT,
                     b"x" * MAX_LIMIT + b"y"):
            path.write_bytes(data)
            before = path.stat()
            for limit in (0, 1, 8, MAX_LIMIT):
                for chunk_limit in (1, 3, MAX_LIMIT):
                    host = ScratchFileHost(scratch, chunk_limit)
                    expected = ("TooLong" if len(data) > limit else
                                "Valid" if valid_utf8(data) else "InvalidUtf8")
                    result = assert_case("real scratch file", os.fsencode(path), limit, host,
                                         {"reason": expected, "prefix": data[:limit],
                                          "close_ok": True})
                    # Prove no content mutation by the reference adapter,
                    # not a guarantee about external readers or atime.
                    assert path.read_bytes() == data
                    assert path.stat().st_mtime_ns == before.st_mtime_ns
                    assert host.file is None
                    assert host.position_at_close == min(len(data), limit + 1)
                    assert sum(len(event[2] or b"") for event in result["read_trace"]) == min(
                        len(data), limit + 1
                    )
                    count += 1
        folder = scratch / "folder"
        folder.mkdir()
        link = scratch / "sample-link"
        link.symlink_to(path)
        for rejected in (folder, link, scratch / "missing"):
            host = ScratchFileHost(scratch, MAX_LIMIT)
            assert_case("nonregular or missing", os.fsencode(rejected), 8, host,
                        {"reason": "OpenError", "opened": False, "read_attempts": 0})
            assert host.file is None
            count += 1
    return count


if __name__ == "__main__":
    print(f"Specification oracle only: {named_cases()} named file outcomes, "
          f"{exhaustive_short_schedules()} partition/close schedules, "
          f"{invalid_lifecycle()} invalid lifecycle/schedule cases, "
          f"{scratch_files()} scratch-file observations passed.")
