"""Independent abstract data traces for proposed owned-sequence teaching cases.

Not a source parser, compiler, host allocator or proof admission mechanism.
"""
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
import sys


@dataclass(frozen=True)
class Sample:
    tick: int
    reading: int
    tags: tuple


FALLBACK = Sample(0,0,(0,0))
FIRST = Sample(7,-32768,(1,255))
SECOND = Sample(9,32767,(255,0))
THIRD = Sample(11,42,(0,127))
OVERWRITE = Sample(88,-1,(9,9))


def integer(value, low, high):
    return type(value) is int and low <= value <= high


def typed(shape, value):
    if shape == "sample":
        return (type(value) is Sample and integer(value.tick,0,(1<<64)-1)
                and integer(value.reading,-32768,32767)
                and type(value.tags) is tuple and len(value.tags) == 2
                and all(integer(tag,0,255) for tag in value.tags))
    if shape == "i16":
        return integer(value,-32768,32767)
    if shape == "u16":
        return integer(value,0,65535)
    if shape == "u64":
        return integer(value,0,(1<<64)-1)
    if shape == "bool":
        return type(value) is bool
    if shape == "empty_u8":
        return type(value) is tuple and not value
    raise AssertionError(shape)


def encode(shape, value):
    assert typed(shape,value), (shape,value)
    if shape == "sample":
        return f"s({value.tick},{value.reading},{value.tags[0]},{value.tags[1]})"
    if shape == "empty_u8":
        return "a()"
    if shape == "bool":
        return "b1" if value else "b0"
    return f"{shape}({value})"


def cost(shape):
    return 4 if shape == "sample" else 1


@dataclass(frozen=True)
class Owner:
    identity: int
    shape: str
    capacity: int
    prefix: tuple

    def snapshot(self,name):
        items = ";".join(encode(self.shape,item) for item in self.prefix)
        return f"{name}@{self.identity}:{self.shape}:{self.capacity}:[{items}]"


class Sequence:
    def __init__(self,responses):
        self.responses = tuple(responses)
        self.cursor = 0
        self.next_identity = 1
        self.owners = {}
        self.retired = set()
        self.rows = []
        self.peak_owners = self.peak_cells = 0

    def step(self,operation,name,detail,result):
        # Frame includes all peers, not merely the selected owner.
        for owner in self.owners.values():
            assert owner.identity not in self.retired
            assert len(owner.prefix) <= owner.capacity <= 64//cost(owner.shape)
            assert all(typed(owner.shape,item) for item in owner.prefix)
        assert len({owner.identity for owner in self.owners.values()}) == len(self.owners) <= 4
        cells = sum(o.capacity*cost(o.shape) for o in self.owners.values())
        assert cells <= 256
        self.peak_owners = max(self.peak_owners,len(self.owners))
        self.peak_cells = max(self.peak_cells,cells)
        live = ",".join(self.owners[n].snapshot(n) for n in sorted(self.owners)) or "-"
        self.rows.append("|".join(("E",operation,name,detail,result,live)))

    def empty(self,name,shape):
        assert name not in self.owners
        self.owners[name] = Owner(self.next_identity,shape,0,())
        self.next_identity += 1
        self.step("empty",name,shape,"-")

    def reserve(self,name,target):
        old = self.owners[name]
        assert type(target) is int and 0 <= target <= 64//cost(old.shape)
        if target <= old.capacity:
            status, response = True,"-"
        else:
            assert self.cursor < len(self.responses), "missing abstract reserve response"
            status = self.responses[self.cursor]
            assert type(status) is bool
            self.cursor += 1
            response = "A" if status else "D"
            if status:
                self.owners[name] = replace(old,capacity=target)
        self.step("reserve",name,f"{target},{response}",encode("bool",status))
        return status

    def push(self,name,item):
        old = self.owners[name]
        assert typed(old.shape,item)
        status = len(old.prefix) < old.capacity
        if status:
            self.owners[name] = replace(old,prefix=old.prefix+(item,))
        self.step("push",name,encode(old.shape,item),encode("bool",status))
        return status

    def at(self,name,index):
        owner = self.owners[name]
        assert type(index) is int and 0 <= index < len(owner.prefix)
        item = owner.prefix[index]
        self.step("at",name,str(index),encode(owner.shape,item))
        return item

    def length(self,name):
        length = len(self.owners[name].prefix)
        self.step("len",name,"-",encode("u64",length))
        return length

    def move(self,source,dest):
        assert dest not in self.owners
        owner = self.owners.pop(source)
        self.owners[dest] = owner
        self.step("move",source,dest,str(owner.identity))

    def drop(self,name):
        owner = self.owners.pop(name)
        assert owner.identity not in self.retired
        self.retired.add(owner.identity)
        self.step("drop",name,"-",owner.snapshot(name))

    def returned(self,shape,value):
        assert not self.owners
        assert self.retired == set(range(1,self.next_identity))
        assert self.cursor == len(self.responses), "trace must use its exact chosen prefix"
        self.step("return","-","-",encode(shape,value))
        return encode(shape,value)


def record_samples(model):
    m = model
    m.empty("samples","sample")
    if not m.reserve("samples",2):
        m.drop("samples")
        return FALLBACK
    assert m.push("samples",FIRST)
    assert m.push("samples",SECOND)
    assert not m.push("samples",THIRD)
    assert m.reserve("samples",1)
    copied = m.at("samples",0)
    assert copied == FIRST
    # An ordinary copied local is replaced, not a loan into the owner.
    copied = OVERWRITE
    assert copied != FIRST
    if m.reserve("samples",3):
        assert m.push("samples",THIRD)
        m.move("samples","moved")
        observed = m.at("moved",0)
        assert observed == FIRST
        m.drop("moved")
    else:
        observed = m.at("samples",1)
        assert observed == SECOND
        m.drop("samples")
    return observed


def signed_scalar(model):
    m = model
    m.empty("values","i16")
    assert m.reserve("values",0)
    assert not m.push("values",32767)
    if not m.reserve("values",1):
        m.drop("values")
        return -1
    assert m.push("values",-32768)
    assert not m.push("values",32767)
    assert m.reserve("values",1)
    m.move("values","moved")
    observed = m.at("moved",0)
    m.drop("moved")
    assert observed == -32768
    return observed


def mixed_lengths(model):
    m = model
    m.empty("values","u16")
    m.empty("flags","bool")
    ready = m.reserve("values",2)
    if ready:
        assert m.push("values",65535)
        assert m.push("values",0)
    flags = m.reserve("flags",1)
    if flags:
        assert m.push("flags",True)
    m.move("values","moved")
    value_count = m.length("moved")
    flag_count = m.length("flags")
    m.drop("moved")
    m.drop("flags")
    return value_count if ready else flag_count


def zero_width_value(model):
    m = model
    m.empty("values","empty_u8")
    assert not m.push("values",())
    if not m.reserve("values",1):
        m.drop("values")
        return True
    assert m.push("values",())
    copied = m.at("values",0)
    assert copied == ()
    assert not m.push("values",copied)
    m.drop("values")
    return True


def traces():
    cases = (
        ("record_samples",record_samples,"sample",[(False,),(True,False),(True,True)],
         {FALLBACK,FIRST,SECOND}),
        ("signed_scalar",signed_scalar,"i16",[(False,),(True,)],{-1,-32768}),
        ("mixed_lengths",mixed_lengths,"u64",list(product((False,True),repeat=2)),{0,1,2}),
        ("zero_width_value",zero_width_value,"bool",[(False,),(True,)],{True}),
    )
    for name,function,shape,schedules,allowed in cases:
        observed = set()
        for decisions in schedules:
            m = Sequence(decisions)
            result = function(m)
            result_encoded = m.returned(shape,result)
            observed.add(result)
            bits = "".join("A" if d else "D" for d in decisions)
            retired = ",".join(map(str,sorted(m.retired))) or "-"
            yield "|".join(("S",name,bits,result_encoded,str(m.cursor),
                            str(m.peak_owners),str(m.peak_cells),retired))
            yield from m.rows
            yield "X"
        # Equality here is the ordinary Python oracle on typed expected
        # values. Assert the exact finite set, not just inclusion.
        assert observed == allowed, (name,observed,allowed)


def main():
    rows = list(traces())
    content = "\n".join(rows) + "\n"
    if len(sys.argv) > 1:
        target = Path(sys.argv[1])
        if "--check" in sys.argv[2:]:
            assert target.read_text(encoding="utf-8") == content
        else:
            target.write_text(content,encoding="utf-8",newline="\n")
    print(f"{sum(r.startswith('S|') for r in rows)} complete abstract schedules, "
          f"{sum(r.startswith('E|') for r in rows)} owner/result steps; "
          "exact finite results and cleanup checked")


if __name__ == "__main__":
    main()
