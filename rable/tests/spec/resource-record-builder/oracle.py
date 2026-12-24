"""Independent pure logical record-builder oracle; not compiler admission."""
from dataclasses import dataclass, replace
import itertools
from pathlib import Path
import sys


CAP = 64
OWNER_LIMIT = 4
FIRST = b"\x01A"
SECOND = b"\x02\x00\xff"
PEER = b"\x7f"


@dataclass(frozen=True)
class Owner:
    identity: int
    capacity: int
    prefix: bytes


@dataclass(frozen=True)
class Event:
    operation: str
    place: str
    before: tuple
    after: tuple
    result: object
    argument: object = None


class AbstractOwners:
    """One owning place per opaque logical identity, no host backing."""
    def __init__(self, decisions=()):
        self.places = {}
        self.retired = set()
        self.next_identity = 1
        self.decisions = tuple(decisions)
        self.used = 0
        self.events = []

    def snapshot(self):
        return tuple(sorted(self.places.items()))

    def get(self, place):
        if place not in self.places:
            raise ValueError("unavailable owner")
        return self.places[place]

    def _record(self, operation, place, before, result, argument=None):
        after = self.snapshot()
        identities = [o.identity for _, o in after]
        assert len(identities) == len(set(identities)) <= OWNER_LIMIT
        assert not self.retired.intersection(identities)
        assert all(0 <= len(o.prefix) <= o.capacity <= CAP for _, o in after)
        # Single-owner operations frame every other owning place exactly.
        if operation != "pass":
            for name, state in before:
                if name != place:
                    assert self.places[name] == state
        self.events.append(Event(operation, place, before, after, result, argument))

    def make(self, place):
        if place in self.places:
            raise ValueError("live owner destination")
        if len(self.places) == OWNER_LIMIT:
            raise ValueError("live owner limit")
        before = self.snapshot()
        state = Owner(self.next_identity, 0, b"")
        self.next_identity += 1
        self.places[place] = state
        self._record("make", place, before, state)
        return state

    def reserve(self, place, target):
        old = self.get(place)
        if type(target) is not int or not 0 <= target <= CAP:
            raise ValueError("outside admitted capacity domain")
        before = self.snapshot()
        if target <= old.capacity:
            ok = True
        else:
            if self.used == len(self.decisions):
                raise ValueError("unspecified growth response")
            ok = self.decisions[self.used]
            assert type(ok) is bool
            self.used += 1
            if ok:
                self.places[place] = replace(old, capacity=target)
        self._record("reserve", place, before, ok, target)
        return ok

    def push(self, place, octet):
        if type(octet) is not int or not 0 <= octet <= 255:
            raise ValueError("not a byte")
        old = self.get(place)
        before = self.snapshot()
        ok = len(old.prefix) < old.capacity
        if ok:
            self.places[place] = replace(old, prefix=old.prefix + bytes([octet]))
        self._record("push", place, before, ok, octet)
        return ok

    def length(self, place):
        state = self.get(place)
        before = self.snapshot()
        result = len(state.prefix)
        self._record("len", place, before, result)
        return result

    def at(self, place, index):
        state = self.get(place)
        if type(index) is not int or not 0 <= index < len(state.prefix):
            raise ValueError("not an initialized index")
        before = self.snapshot()
        result = state.prefix[index]
        self._record("at", place, before, result, index)
        return result

    def move(self, old, dest):
        owner = self.get(old)
        if dest in self.places:
            raise ValueError("live owner destination")
        before = self.snapshot()
        del self.places[old]
        self.places[dest] = owner
        for name, peer in before:
            if name != old:
                assert self.places[name] == peer
        self._record("pass", old, before, owner.identity, dest)

    def drop(self, place):
        owner = self.get(place)
        before = self.snapshot()
        del self.places[place]
        assert owner.identity not in self.retired
        self.retired.add(owner.identity)
        self._record("drop", place, before, owner.identity)


def checked_prefix(model, place, expected):
    size = model.length(place)
    assert size == len(expected)
    assert bytes(model.at(place, i) for i in range(size)) == expected


def finish(model, code, journal, peer=None):
    """Observe exactly before explicit disposal, not after losing authority."""
    state = model.get(journal)
    other = None if peer is None else model.get(peer)
    if peer is not None:
        model.drop(peer)
    model.drop(journal)
    assert not model.places
    return {
        "exit": code,
        "journal": state,
        "peer": other,
        "used": model.used,
        "retired": frozenset(model.retired),
        "events": tuple(model.events),
    }


def journal(decisions):
    model = AbstractOwners(decisions)
    original = model.make("journal")
    if not model.reserve("journal", 2):
        checked_prefix(model, "journal", b"")
        return finish(model, 20, "journal")
    for octet in FIRST:
        assert model.push("journal", octet)
    model.make("peer")
    if not model.reserve("peer", 1):
        checked_prefix(model, "journal", FIRST)
        checked_prefix(model, "peer", b"")
        return finish(model, 21, "journal", "peer")
    assert model.push("peer", PEER[0])
    before = model.get("journal")
    assert not model.push("journal", 170)
    assert model.get("journal") == before
    model.move("journal", "current")
    assert model.get("current").identity == original.identity
    assert model.get("current") == before
    checked_prefix(model, "current", FIRST)
    checked_prefix(model, "peer", PEER)
    if not model.reserve("current", 5):
        checked_prefix(model, "current", FIRST)
        checked_prefix(model, "peer", PEER)
        return finish(model, 22, "current", "peer")
    for octet in SECOND:
        assert model.push("current", octet)
    checked_prefix(model, "current", FIRST + SECOND)
    checked_prefix(model, "peer", PEER)
    return finish(model, 42, "current", "peer")


def branch_matrix():
    count = 0
    for initial, peer, growth in itertools.product((False, True), repeat=3):
        decisions = (initial, peer, growth)
        result = journal(decisions)
        if not initial:
            expected = (20, 1, Owner(1, 0, b""), None)
        elif not peer:
            expected = (21, 2, Owner(1, 2, FIRST), Owner(2, 0, b""))
        elif not growth:
            expected = (22, 3, Owner(1, 2, FIRST), Owner(2, 1, PEER))
        else:
            expected = (42, 3, Owner(1, 5, FIRST + SECOND), Owner(2, 1, PEER))
        actual = (result["exit"], result["used"], result["journal"], result["peer"])
        assert actual == expected, (decisions, actual, expected)
        assert result["retired"] == frozenset({1} if not initial else {1, 2})
        live = result["events"][-1].after
        assert not live
        events = result["events"]
        reserves = [e for e in events if e.operation == "reserve"]
        assert len(reserves) == result["used"]
        for e in reserves:
            before, after = dict(e.before), dict(e.after)
            old, new = before[e.place], after[e.place]
            assert old.identity == new.identity and old.prefix == new.prefix
            if not e.result:
                assert old == new
        passes = [e for e in events if e.operation == "pass"]
        assert len(passes) == int(initial and peer)
        if passes:
            e = passes[0]
            before, after = dict(e.before), dict(e.after)
            assert "journal" not in after
            assert after["current"] == before["journal"]
            assert before["peer"] == after["peer"]
        pushes = [e for e in events if e.operation == "push"]
        assert len(pushes) == (0 if not initial else 2 if not peer else 4 if not growth else 7)
        if initial and peer:
            failed = [e for e in pushes if not e.result]
            assert len(failed) == 1 and failed[0].before == failed[0].after
        count += 1
    return count


def prepared(capacity, prefix, decisions=()):
    # Test reusable helpers from arbitrary *legal* already-initialized
    # state, obtained here by ordinary abstract construction.
    model = AbstractOwners((True,) + tuple(decisions) if capacity else decisions)
    model.make("v")
    assert model.reserve("v", capacity)
    for octet in prefix:
        assert model.push("v", octet)
    return model


def reusable_reserve_cases():
    count = 0
    for cap in (0, 1, 2, 63, 64):
        prefix = bytes(range(cap // 2))
        for target in range(CAP + 1):
            for decision in (False, True):
                model = prepared(cap, prefix, (decision,))
                old = model.get("v")
                used = model.used
                ok = model.reserve("v", target)
                grows = target > cap
                expected_ok = not grows or decision
                expected_cap = target if grows and decision else cap
                assert ok == expected_ok
                assert model.get("v") == Owner(old.identity, expected_cap, old.prefix)
                assert model.used == used + int(grows)
                model.drop("v")
                count += 1
    return count


def reusable_push_cases():
    count = 0
    for cap in (0, 1, 2, 63, 64):
        for size in {0, max(0, cap - 1), cap}:
            prefix = bytes((7 * i) & 255 for i in range(size))
            for byte in range(256):
                model = prepared(cap, prefix)
                old = model.get("v")
                used = model.used
                ok = model.push("v", byte)
                expected = prefix + bytes([byte]) if size < cap else prefix
                assert ok == (size < cap)
                assert model.get("v") == Owner(old.identity, cap, expected)
                assert model.used == used
                model.drop("v")
                count += 1
    return count


def rejected_boundaries():
    def rejects(operation, expected):
        try:
            operation()
        except ValueError as error:
            assert str(error) == expected, error
        else:
            raise AssertionError("invalid abstract operation accepted")

    count = 0
    model = AbstractOwners()
    first = model.make("v")
    second = model.make("peer")
    assert first.identity != second.identity and first.prefix == second.prefix
    model.move("v", "w")
    rejects(lambda: model.get("v"), "unavailable owner")
    rejects(lambda: model.drop("v"), "unavailable owner")
    rejects(lambda: model.move("w", "peer"), "live owner destination")
    rejects(lambda: model.reserve("w", 65), "outside admitted capacity domain")
    rejects(lambda: model.reserve("w", 1), "unspecified growth response")
    count += 5
    model.drop("w")
    model.drop("peer")
    third = model.make("v")
    assert third.identity not in (first.identity, second.identity)
    assert third.identity not in model.retired
    model.drop("v")
    rejects(lambda: model.drop("v"), "unavailable owner")
    count += 1
    model = AbstractOwners((True,))
    model.make("v")
    assert model.reserve("v", 64)
    rejects(lambda: model.at("v", 0), "not an initialized index")
    count += 1
    for name in ("b", "c", "d"):
        model.make(name)
    rejects(lambda: model.make("e"), "live owner limit")
    count += 1
    for name in ("v", "b", "c", "d"):
        model.drop(name)
    return count


def snapshot_text(snapshot):
    """Stable test-local names and 1-based creation ordinals, not addresses."""
    return ",".join(
        f"{place}@{owner.identity}:{owner.capacity}:{owner.prefix.hex() or '-'}"
        for place, owner in snapshot
    ) or "-"


def trace_text():
    """Deterministic cross-language fixture for independent reference checks."""
    lines = []
    for decisions in itertools.product((False, True), repeat=3):
        report = journal(decisions)
        bits = "".join(str(int(bit)) for bit in decisions)
        retired = ",".join(map(str, sorted(report["retired"])))
        lines.append(f"S|{bits}|{report['exit']}|{report['used']}|{retired}")
        for event in report["events"]:
            argument = "-" if event.argument is None else str(event.argument)
            if isinstance(event.result, Owner):
                result = event.result.identity
            elif type(event.result) is bool:
                result = int(event.result)
            else:
                result = event.result
            lines.append(
                f"E|{event.operation}|{event.place}|{argument}|{result}|"
                f"{snapshot_text(event.before)}|{snapshot_text(event.after)}"
            )
        lines.append("X")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit-trace"]:
        print(trace_text(), end="")
        raise SystemExit(0)
    if len(sys.argv) != 1:
        raise SystemExit("usage: oracle.py [--emit-trace]")
    fixture = Path(__file__).with_name("journal.trace")
    assert fixture.read_text(encoding="ascii") == trace_text(), "journal.trace differs from oracle"
    print(f"Pure logical specification only: {branch_matrix()} decision schedules, "
          f"{reusable_reserve_cases()} reserve helper cases, "
          f"{reusable_push_cases()} push helper cases, "
          f"{rejected_boundaries()} invalid abstract operations refused; "
          "checked-in trace matches.")
