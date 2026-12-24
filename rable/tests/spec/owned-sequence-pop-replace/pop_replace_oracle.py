"""Independent data-only conditional sequence outcomes; no compiler or allocation."""
from dataclasses import replace
from pathlib import Path
import sys

# Reuse the earlier independent immutable owner/shape/response model.
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"owned-sequence-examples"))
from oracle import (Sequence, encode, typed, FALLBACK, FIRST, SECOND)  # noqa: E402

MAX_U64 = (1<<64)-1


def optional(shape, value):
    return "none" if value is None else f"some({encode(shape,value)})"


class Updates(Sequence):
    def pop(self,name):
        before = self.owners[name]
        peers = {n:s for n,s in self.owners.items() if n != name}
        cursor = self.cursor
        old = None
        if before.prefix:
            old = before.prefix[-1]
            self.owners[name] = replace(before,prefix=before.prefix[:-1])
        after = self.owners[name]
        assert (after.identity,after.shape,after.capacity) == (
            before.identity,before.shape,before.capacity)
        assert after.prefix == (before.prefix if old is None else before.prefix[:-1])
        assert peers == {n:s for n,s in self.owners.items() if n != name}
        assert self.cursor == cursor
        self.step("pop",name,"-",optional(before.shape,old))
        return old

    def replace_at(self,name,index,value):
        before = self.owners[name]
        assert typed(before.shape,value)
        assert type(index) is int and 0 <= index <= MAX_U64
        peers = {n:s for n,s in self.owners.items() if n != name}
        cursor = self.cursor
        old = None
        if index < len(before.prefix):
            old = before.prefix[index]
            self.owners[name] = replace(before,prefix=before.prefix[:index]+(value,)+before.prefix[index+1:])
        after = self.owners[name]
        assert (after.identity,after.shape,after.capacity,len(after.prefix)) == (
            before.identity,before.shape,before.capacity,len(before.prefix))
        if old is None:
            assert after == before
        else:
            assert all(x == (value if i == index else before.prefix[i])
                       for i,x in enumerate(after.prefix))
        assert peers == {n:s for n,s in self.owners.items() if n != name}
        assert self.cursor == cursor
        self.step("replace",name,f"{index},{encode(before.shape,value)}",optional(before.shape,old))
        return old


def scalar_update(m):
    m.empty("v","i16")
    assert m.pop("v") is None
    assert m.replace_at("v",MAX_U64,7) is None
    if not m.reserve("v",2):
        m.drop("v")
        return -1
    assert m.pop("v") is None
    assert m.replace_at("v",1,7) is None
    assert m.push("v",-32768)
    assert m.push("v",32767)
    assert not m.push("v",123)
    saved = m.replace_at("v",1,-5)
    assert saved == 32767
    assert m.replace_at("v",2,7) is None
    assert m.pop("v") == -5
    assert m.replace_at("v",1,7) is None
    assert m.push("v",saved)
    result = m.pop("v")
    assert result == 32767
    assert m.pop("v") == -32768
    assert m.pop("v") is None
    m.drop("v")
    return result


def record_update(m):
    m.empty("v","sample")
    if not m.reserve("v",1):
        m.drop("v")
        return FALLBACK
    assert m.push("v",FIRST)
    saved = m.replace_at("v",0,SECOND)
    assert saved == FIRST
    assert m.replace_at("v",MAX_U64,FIRST) is None
    assert m.pop("v") == SECOND
    assert m.replace_at("v",0,SECOND) is None
    assert m.push("v",saved)
    observed = m.pop("v")
    assert observed == FIRST
    m.drop("v")
    return observed


def zero_width_update(m):
    m.empty("v","empty_u8")
    assert m.pop("v") is None
    if not m.reserve("v",1):
        m.drop("v")
        return True
    assert m.replace_at("v",0,()) is None
    assert m.push("v",())
    copied = m.replace_at("v",0,())
    assert copied == () and copied is not None
    removed = m.pop("v")
    assert removed == () and removed is not None
    assert m.push("v",copied)
    assert m.pop("v") == ()
    assert m.pop("v") is None
    m.drop("v")
    return True


def traces():
    cases = (
        ("scalar_update",scalar_update,"i16",{-1,32767}),
        ("record_update",record_update,"sample",{FALLBACK,FIRST}),
        ("zero_width_update",zero_width_update,"bool",{True}),
    )
    for name,function,shape,allowed in cases:
        observed = set()
        for available in (False,True):
            m = Updates((available,))
            value = function(m)
            result = m.returned(shape,value)
            observed.add(value)
            retired = ",".join(map(str,sorted(m.retired))) or "-"
            yield "|".join(("S",name,"A" if available else "D",result,str(m.cursor),
                            str(m.peak_owners),str(m.peak_cells),retired))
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
    print(f"{sum(r.startswith('S|') for r in rows)} complete ordinary schedules, "
          f"{sum(r.startswith('E|') for r in rows)} exact owner/result steps; "
          "typed Some/None, prefix/capacity preservation and finite results checked")


if __name__ == "__main__":
    main()
