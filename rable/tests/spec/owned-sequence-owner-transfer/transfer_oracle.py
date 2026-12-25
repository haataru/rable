"""Independent data-only owner-transfer teaching traces.

No compiler, source interpreter, physical descriptor, allocator or executable
admission. Reuse earlier mathematical initialized-prefix operations.
"""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"owned-sequence-pop-replace"))
from pop_replace_oracle import Updates  # noqa: E402
from oracle import FALLBACK, FIRST, SECOND, encode, typed  # noqa: E402


@dataclass(frozen=True)
class Frame:
    activation: int
    function: str
    caller: str
    arguments: tuple
    captured: tuple
    frontier: int

    @property
    def label(self):
        return f"{self.activation}.{self.function}"

    def argument_detail(self):
        return f"{self.caller}:[{';'.join(self.arguments)}]"

    def old_owner(self,formal):
        return dict(self.captured)[formal]


class Transfers(Updates):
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
        """Capture copy values and take exact owner snapshots before the call."""
        caller = self.frame.label if self.frames else "-"
        activation = self.next_activation
        self.next_activation += 1
        label = f"{activation}.{function}"
        captured = []
        details = []
        takes = []
        for mode, first, second in arguments:
            if mode == "copy":
                assert typed(first,second)
                details.append(f"copy({encode(first,second)})")
            else:
                assert mode == "take" and first.startswith(caller+".")
                assert first not in [source for source,_ in takes]
                assert second not in [formal for _,formal in takes]
                owner = self.owners[first]
                captured.append((second,owner))
                details.append(f"take({owner.snapshot(first)})")
                takes.append((first,second))
        frame = Frame(activation,function,caller,tuple(details),tuple(captured),self.next_identity)
        # Taken descriptors change their local binding exactly once; their
        # entry snapshots above are immutable data, never another live owner.
        for source, formal in takes:
            owner = self.owners.pop(source)
            target = f"{label}.{formal}"
            assert target not in self.owners
            self.owners[target] = owner
        self.frames.append(frame)
        self.peak_depth = max(self.peak_depth,len(self.frames))
        assert self.peak_depth <= 8
        self.step("enter","-",frame.argument_detail(),"-")
        return frame

    def local(self,name):
        return f"{self.frame.label}.{name}"

    def return_owner(self,frame,name,origin,states,dest):
        assert self.frame == frame
        source = self.local(name)
        owner = self.owners[source]
        assert [n for n in self.owners if n.startswith(frame.label+".")] == [source]
        if origin == "fresh":
            assert owner.identity >= frame.frontier
            assert owner.identity not in {old.identity for _,old in frame.captured}
        else:
            assert owner.identity == frame.old_owner(origin).identity
            assert owner.shape == frame.old_owner(origin).shape
        assert (owner.capacity,owner.prefix) in states
        # The return observation is pre-transfer: the single returned
        # descriptor is still in the callee. Resume observes that exact
        # descriptor in a fresh caller binding, never both.
        self.step("return","-",frame.argument_detail(),f"owner({owner.snapshot(source)})")
        moved = self.owners.pop(source)
        self.frames.pop()
        target = self.local(dest)
        assert target not in self.owners
        self.owners[target] = moved
        self.step("resume",target,str(frame.activation),f"owner({moved.snapshot(target)})")

    def return_value(self,frame,shape,value,allowed):
        assert self.frame == frame
        assert not any(n.startswith(frame.label+".") for n in self.owners)
        if shape == "unit":
            assert value is None
            encoded = "unit"
        else:
            assert typed(shape,value)
            encoded = encode(shape,value)
        assert value in allowed
        self.step("return","-",frame.argument_detail(),encoded)
        self.frames.pop()
        return value

    def finish(self):
        assert not self.frames and not self.owners
        assert self.retired == set(range(1,self.next_identity))
        assert self.cursor == len(self.responses)


def fresh_sample(m,item,dest):
    frame = m.enter("fresh_sample",(("copy","sample",item),))
    own = m.local("buffer")
    m.empty(own,"sample")
    if m.reserve(own,2):
        assert m.push(own,item)
    m.return_owner(frame,"buffer","fresh",[(0,()),(2,(item,))],dest)


def append(m,source,item,dest):
    frame = m.enter("append",(("take",source,"input"),("copy","sample",item)))
    old = frame.old_owner("input")
    m.move(m.local("input"),m.local("buffer"))
    m.push(m.local("buffer"),item)
    states = [(old.capacity,old.prefix),(old.capacity,old.prefix+(item,))]
    m.return_owner(frame,"buffer","input",states,dest)


def relay(m,source,item,dest):
    frame = m.enter("relay",(("take",source,"input"),("copy","sample",item)))
    old = frame.old_owner("input")
    append(m,m.local("input"),item,"returned")
    states = [(old.capacity,old.prefix),(old.capacity,old.prefix+(item,))]
    m.return_owner(frame,"returned","input",states,dest)


def record_transfer(m):
    frame = m.enter("main")
    peer = m.local("peer")
    m.empty(peer,"u16")
    if m.reserve(peer,1):
        assert m.push(peer,65535)
    suspended = m.owners[peer]
    fresh_sample(m,FIRST,"seed")
    initial = m.owners[m.local("seed")]
    relay(m,m.local("seed"),SECOND,"filled")
    assert m.local("seed") not in m.owners
    assert m.owners[m.local("filled")].identity == initial.identity
    assert m.owners[peer] == suspended
    assert m.length(peer) == len(suspended.prefix)
    previous = m.pop(m.local("filled"))
    m.drop(m.local("filled"))
    m.drop(peer)
    result = FALLBACK if previous is None else previous
    return m.return_value(frame,"sample",result,{FALLBACK,SECOND})


def replace_fresh(m,source,item,dest):
    frame = m.enter("replace_fresh",(("take",source,"input"),("copy","i16",item)))
    old = frame.old_owner("input")
    m.drop(m.local("input"))
    own = m.local("replacement")
    m.empty(own,"i16")
    assert m.owners[own].identity != old.identity
    if m.reserve(own,1):
        assert m.push(own,item)
    m.return_owner(frame,"replacement","fresh",[(0,()),(1,(item,))],dest)


def retain_right(m,left,right,dest):
    frame = m.enter("retain_right",(("take",left,"left"),("take",right,"right")))
    old = frame.old_owner("right")
    m.drop(m.local("left"))
    m.return_owner(frame,"right","right",[(old.capacity,old.prefix)],dest)


def retire_empty(m,source):
    frame = m.enter("retire_empty",(("take",source,"peer"),))
    m.drop(m.local("peer"))
    return m.return_value(frame,"unit",None,{None})


def scalar_transfer(m):
    frame = m.enter("main")
    marker = m.local("marker")
    m.empty(marker,"empty_u8")
    suspended = m.owners[marker]
    older = m.local("older")
    m.empty(older,"i16")
    if m.reserve(older,1):
        assert m.push(older,-32768)
    old = m.owners[older]
    replace_fresh(m,older,32767,"fresh")
    fresh = m.local("fresh")
    current = m.owners[fresh]
    assert current.identity != old.identity and old.identity in m.retired
    left = m.local("left")
    m.empty(left,"i16")
    retain_right(m,left,fresh,"chosen")
    chosen = m.local("chosen")
    assert m.owners[chosen] == current
    assert m.owners[marker] == suspended
    assert retire_empty(m,marker) is None
    previous = m.pop(chosen)
    m.drop(chosen)
    result = -1 if previous is None else previous
    return m.return_value(frame,"i16",result,{-1,32767})


def traces():
    for name,function,shape,allowed in (
        ("record_transfer",record_transfer,"sample",{FALLBACK,SECOND}),
        ("scalar_transfer",scalar_transfer,"i16",{-1,32767}),
    ):
        observed = set()
        for decisions in product((False,True),repeat=2):
            m = Transfers(decisions)
            actual = function(m)
            m.finish()
            observed.add(actual)
            exact = (SECOND if decisions[1] else FALLBACK) if name == "record_transfer" else (32767 if decisions[1] else -1)
            assert actual == exact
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
    print(f"{sum(r.startswith('S|') for r in rows)} complete transfer schedules, "
          f"{sum(r.startswith('E|') for r in rows)} exact boundary/owner steps; "
          "fresh/transfer provenance, complete prefix relations and cleanup checked")


if __name__ == "__main__":
    main()
