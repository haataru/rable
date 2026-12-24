"""Independent finite data model for copy-only helper teaching sources.

Explicit frames and immutable argument captures; no source interpretation,
host allocation, native code, execution admission or compiler dependency.
"""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"owned-sequence-pop-replace"))
from pop_replace_oracle import Updates  # noqa: E402
from oracle import FALLBACK, FIRST, encode, typed  # noqa: E402


@dataclass(frozen=True)
class Frame:
    activation: int
    function: str
    caller: str
    arguments: tuple

    @property
    def label(self):
        return f"{self.activation}.{self.function}"

    def argument_detail(self):
        args = ";".join(encode(shape,value) for shape,value in self.arguments)
        return f"{self.caller}:[{args}]"


class Calls(Updates):
    def __init__(self,responses):
        super().__init__(responses)
        self.frames = []
        self.next_activation = 0
        self.peak_depth = 0

    @property
    def frame(self):
        return self.frames[-1]

    def step(self,operation,name,detail,result):
        super().step(operation,name,detail,result)
        row = self.rows.pop()
        assert row.startswith("E|")
        self.rows.append(f"E|{self.frame.label}|{row[2:]}")

    def enter(self,function,arguments=()):
        # Every argument is a complete immutable ordinary value. The
        # new frame has a fresh activation, while all other owner frames
        # remain in the globally observed descriptor table.
        assert all(typed(shape,value) for shape,value in arguments)
        caller = self.frame.label if self.frames else "-"
        frame = Frame(self.next_activation,function,caller,tuple(arguments))
        self.next_activation += 1
        self.frames.append(frame)
        self.peak_depth = max(self.peak_depth,len(self.frames))
        assert self.peak_depth <= 8
        self.step("enter","-",frame.argument_detail(),"-")
        return frame

    def local(self,name):
        return f"{self.frame.label}.{name}"

    def leave(self,frame,shape,value,allowed):
        assert self.frame == frame
        if shape == "unit":
            assert value is None
            encoded = "unit"
        else:
            assert typed(shape,value)
            encoded = encode(shape,value)
        # Compare actual return to captured entry values/literal alternatives,
        # not a summary assumed to be true. In this small model every
        # expected ordinary helper edge has exact cleanup as well.
        assert value in allowed, (frame,value,allowed)
        assert not any(name.startswith(frame.label+".") for name in self.owners)
        self.step("return","-",frame.argument_detail(),encoded)
        self.frames.pop()
        return value

    def finish(self):
        assert not self.frames
        assert not self.owners
        assert self.retired == set(range(1,self.next_identity))
        assert self.cursor == len(self.responses)


def save_sample(m,value):
    frame = m.enter("save_sample",(("sample",value),))
    own = m.local("saved")
    m.empty(own,"sample")
    if m.reserve(own,1):
        assert m.push(own,value)
        actual = m.pop(own)
        assert actual == value
    else:
        actual = FALLBACK
    m.drop(own)
    return m.leave(frame,"sample",actual,{value,FALLBACK})


def replay_sample(m,value):
    frame = m.enter("replay_sample",(("sample",value),))
    next_value = save_sample(m,value)
    # Source result assignment targets the same mutable copy local
    # supplied as the actual. Capture its prior ordinary value first.
    captured = next_value
    next_value = save_sample(m,captured)
    return m.leave(frame,"sample",next_value,{value,FALLBACK})


def record_replay(m):
    frame = m.enter("main")
    owner = m.local("anchor")
    m.empty(owner,"u16")
    if m.reserve(owner,1):
        assert m.push(owner,65535)
    suspended = m.owners[owner]
    output = replay_sample(m,FIRST)
    assert m.owners[owner] == suspended
    observed_length = m.length(owner)
    assert observed_length == len(suspended.prefix)
    m.drop(owner)
    return m.leave(frame,"sample",output,{FIRST,FALLBACK})


def echo_empty(m,value):
    frame = m.enter("echo_empty",(("empty_u8",value),))
    return m.leave(frame,"empty_u8",value,{value})


def visit_empty(m,value):
    frame = m.enter("visit_empty",(("empty_u8",value),))
    copied = echo_empty(m,value)
    own = m.local("scratch")
    m.empty(own,"empty_u8")
    if m.reserve(own,1):
        assert m.push(own,copied)
        # Some of the complete empty array is distinct from None.
        assert m.pop(own) == ()
    m.drop(own)
    return m.leave(frame,"unit",None,{None})


def save_scalar(m,value):
    frame = m.enter("save_scalar",(("i16",value),))
    own = m.local("scratch")
    m.empty(own,"i16")
    if m.reserve(own,1):
        assert m.push(own,value)
        actual = m.pop(own)
        assert actual == value
    else:
        actual = -1
    m.drop(own)
    return m.leave(frame,"i16",actual,{value,-1})


def scalar_and_unit(m):
    frame = m.enter("main")
    assert visit_empty(m,()) is None
    actual = save_scalar(m,-32768)
    return m.leave(frame,"i16",actual,{-32768,-1})


def traces():
    cases = (
        ("record_replay",record_replay,"sample",3,{FIRST,FALLBACK}),
        ("scalar_and_unit",scalar_and_unit,"i16",2,{-32768,-1}),
    )
    for name,function,shape,count,allowed in cases:
        observed = set()
        for decisions in product((False,True),repeat=count):
            m = Calls(decisions)
            actual = function(m)
            m.finish()
            observed.add(actual)
            # Exact schedule/result correlation, not only allowed set.
            if name == "record_replay":
                assert actual == (FIRST if decisions[1] and decisions[2] else FALLBACK)
            else:
                assert actual == (-32768 if decisions[1] else -1)
            bits = "".join("A" if d else "D" for d in decisions)
            retired = ",".join(map(str,sorted(m.retired))) or "-"
            yield "|".join(("S",name,bits,encode(shape,actual),str(m.cursor),
                            str(m.peak_owners),str(m.peak_cells),retired,str(m.peak_depth)))
            yield from m.rows
            yield "X"
        assert observed == allowed


def main():
    rows = list(traces())
    content = "\n".join(rows)+"\n"
    if len(sys.argv)>1:
        target = Path(sys.argv[1])
        if "--check" in sys.argv[2:]:
            assert target.read_text(encoding="utf-8") == content
        else:
            target.write_text(content,encoding="utf-8",newline="\n")
    print(f"{sum(r.startswith('S|') for r in rows)} complete module schedules, "
          f"{sum(r.startswith('E|') for r in rows)} boundary/owner steps; "
          "exact captured helper relations, suspended owner frames and results checked")


if __name__ == "__main__":
    main()
