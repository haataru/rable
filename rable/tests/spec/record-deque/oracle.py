"""Independent data-only record/deque oracle and proof clients."""
from collections import deque
from dataclasses import dataclass, replace
from pathlib import Path
import sys

U64_MAX = (1 << 64) - 1


@dataclass(frozen=True)
class Entry:
    stamp: int
    flag0: bool
    flag1: bool
    delta: int
    byte0: int
    byte1: int


def literal(value):
    return str(value).lower()


def entry_literal(item):
    return ("new Entry { meta:new Meta { stamp:" + str(item.stamp) +
            ", flags:[" + literal(item.flag0) + "," + literal(item.flag1) + "] }" +
            ", delta:" + str(item.delta) + ", bytes:[" +
            str(item.byte0) + "," + str(item.byte1) + "] }")


def source_prelude(source):
    marker = "\n#[verified]\n#[total]\nfn main()"
    assert source.count(marker) == 1
    return source.split(marker)[0] + "\n"


def construct(n, cells, first, used):
    array = "[" + ",".join(map(entry_literal, cells)) + "]"
    if first == used == 0:
        return f"empty::<Entry,const {n}>({array})"
    return f"new BoundedDeque<Entry,const {n}> {{ cells:{array},first:{first},used:{used} }}"


def physical_state(original, first, items):
    """Reconstruct initialized backing from independent logical sequence."""
    physical = list(original)
    for position, item in enumerate(items):
        physical[(first + position) % len(original)] = item
    return physical


def check_state(name, capacity, first, physical, items):
    lines = [f"    assert({name}.first == {first} && {name}.used == {len(items)});"]
    for index, value in enumerate(physical):
        lines.append(f"    assert(same_entry({name}.cells[{index}], {entry_literal(value)}));")
    for offset, value in enumerate(items):
        lines.append(f"    assert(matches_item(peek::<Entry,const {capacity}>"
                     f"({name},{offset}), {entry_literal(value)}));")
    for offset in sorted({len(items), U64_MAX}):
        lines.append(f"    assert(is_variant(peek::<Entry,const {capacity}>"
                     f"({name},{offset}),Option::<Entry>::None));")
    return lines


def cases():
    seeds = (
        Entry(0,False,True,-32768,0,255),
        Entry(65535,True,False,32767,255,0),
        Entry(19,True,True,5,13,37),
    )
    for n in range(4):
        physical = seeds[:n]
        for first in range(max(n,1)):
            for used in range(n+1):
                incoming = Entry(42+n, bool(first%2), bool(used%2),
                                 -used, 127+n, 255-used)
                yield physical, first, used, incoming


def case(index, original, first, used, incoming):
    n = len(original)
    items = (list(original[first:]) + list(original[:first]))[:used]
    lines = ["#[verified]", "#[total]", f"fn case_{index}() -> u64",
             "    ensures { result == 1 }", "{",
             f"    let q = {construct(n,original,first,used)};",
             *check_state("q", n, first, original, items)]
    for operation in ("push_back","push_front","drop_front","drop_back"):
        expected = deque(items)
        new_first = first
        if operation == "push_back" and len(expected) < n:
            expected.append(incoming)
        elif operation == "push_front" and len(expected) < n:
            expected.appendleft(incoming)
            new_first = (first-1) % n
        elif operation == "drop_front" and expected:
            expected.popleft()
            new_first = (first+1) % n
        elif operation == "drop_back" and expected:
            expected.pop()
        physical = physical_state(original,new_first,expected)
        direct = list(original)
        if operation == "push_back" and used < n:
            direct[(first+used)%n] = incoming
        elif operation == "push_front" and used < n:
            direct[new_first] = incoming
        assert physical == direct
        restored = (physical[new_first:] + physical[:new_first])[:len(expected)]
        assert restored == list(expected)
        # Exact record leaves are compared through the verified explicit
        # scalar comparator. Python's deque computes logical order.
        args = f"q,{entry_literal(incoming)}" if operation.startswith("push") else "q"
        name = f"state_{operation}"
        lines.append(f"    let {name} = {operation}::<Entry,const {n}>({args});")
        lines.extend(check_state(name,n,new_first,physical,expected))
    lines.extend(["    return 1;", "}", ""])
    return lines


def positive_client(source, directory):
    inputs = list(cases())
    lines = [source_prelude(source)]
    for index, data in enumerate(inputs):
        lines.extend(case(index,*data))
    # Vary exactly one initialized leaf at a time; no padding or layout
    # comparison is assumed by this independent ordinary record model.
    base = Entry(123,False,True,-32768,0,255)
    different = (replace(base,stamp=124), replace(base,flag0=True),
                 replace(base,flag1=False), replace(base,delta=32767),
                 replace(base,byte0=1), replace(base,byte1=254))
    lines.extend(["#[verified]","#[total]","fn leaf_cases() -> u64",
                  "    ensures { result == 6 }","{",
                  f"    let value = {entry_literal(base)};",
                  f"    assert(same_entry(value,{entry_literal(base)}));"])
    for other in different:
        assert base != other
        lines.append(f"    assert(!same_entry(value,{entry_literal(other)}));")
    lines.extend(["    return 6;","}",""])
    names = []
    for start in range(0,len(inputs),7):
        group = range(start,min(start+7,len(inputs)))
        name = f"group_{len(names)}"
        names.append(name)
        calls = " + ".join(f"case_{i}()" for i in group)
        lines.extend(["#[verified]","#[total]",f"fn {name}() -> u64",
                      f"    ensures {{ result == {len(group)} }}","{",
                      f"    return {calls};","}",""])
    lines.extend(["#[verified]","#[total]","fn main() -> u64",
                  f"    ensures {{ result == {len(inputs)+len(different)} }}",
                  "{","    return " + " + ".join(f"{n}()" for n in names) +
                  " + leaf_cases();","}",""])
    (directory/"record_deque_cases.rb").write_text("\n".join(lines),encoding="utf-8")
    print(f"{len(inputs)} record descriptor cases, {4*len(inputs)} updates, "
          f"{len(different)} single-leaf inequalities")


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old,new)


def negatives(source,directory):
    prelude = source_prelude(source)
    entry = Entry(7,False,True,-1,0,255)
    value = entry_literal(entry)
    def client(body):
        return prelude + "\n#[verified]\n#[total]\nfn main() -> u64 {\n" + body + "\n    return 0;\n}\n"
    other = "struct Other { meta:Meta, delta:i16, bytes:[u8;2] }\n"
    other_value = value.replace("new Entry","new Other",1)
    variants = {
        "runtime_record_equality": replace_once(source,
            "    return left.meta.stamp == right.meta.stamp &&\n"
            "           left.meta.flags[0] == right.meta.flags[0] &&\n"
            "           left.meta.flags[1] == right.meta.flags[1] &&\n"
            "           left.delta == right.delta &&\n"
            "           left.bytes[0] == right.bytes[0] &&\n"
            "           left.bytes[1] == right.bytes[1];",
            "    return left == right;"),
        "ghost_comparator_missing_leaf": replace_once(source,
            "           left.meta.flags[1] == right.meta.flags[1] &&\n",""),
        "ghost_nominal_mismatch": other + client(
            f"    let a:Entry = {value};\n"
            f"    let b:Other = {other_value};\n"
            "    let value = ghost_compare(a,b);\n    assert(value == 0);").replace(
            "\n#[verified]\n#[total]\nfn main()",
            "\n#[verified]\n#[total]\nfn ghost_compare(a:Entry,b:Other) -> u64\n"
            "    ensures { a == b }\n{ return 0; }\n\n#[verified]\n#[total]\nfn main()"),
        "false_nested_physical_frame": replace_once(source,
            "assert(same_entry(denied.cells[2],y));",
            "assert(same_entry(denied.cells[2],entry(20,false,false,32767,255,0)));"),
        "false_nested_payload": replace_once(source,
            "assert(matches_item(peek::<Entry,const 3>(denied,2),z));",
            "assert(matches_item(peek::<Entry,const 3>(denied,2),entry(30,true,false,5,13,38)));"),
        "inactive_payload": client(
            f"    let q = empty::<Entry,const 1>([{value}]);\n"
            "    let absent = peek::<Entry,const 1>(q,0);\n"
            "    let item:Entry = payload(absent,Option::<Entry>::Some,0);\n"
            "    assert(item.meta.flags[0]);"),
        "direct_absent_payload": client(
            "    let absent:Option<Entry> = Option::<Entry>::None;\n"
            "    let item:Entry = payload(absent,Option::<Entry>::Some,0);\n"
            "    assert(item.meta.flags[0]);"),
        "record_abi_overflow": client(
            f"    let q = empty::<Entry,const 4>([{value},{value},{value},{value}]);\n"
            f"    let next = push_back::<Entry,const 4>(q,{value});\n"
            "    assert(next.used == 1);"),
    }
    for name, text in variants.items():
        (directory/f"negative-{name}.rb").write_text(text,encoding="utf-8")
    print(f"{len(variants)} negative clients")


def main():
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    directory = Path(sys.argv[2])
    positive_client(source,directory)
    negatives(source,directory)


if __name__ == "__main__":
    main()
