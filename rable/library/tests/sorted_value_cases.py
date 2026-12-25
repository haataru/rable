"""Independent bounded sorted collection inputs from Python's bisect."""
from bisect import bisect_left, bisect_right
from itertools import combinations_with_replacement
from pathlib import Path
import sys

U64_MAX = (1<<64)-1
I64_MIN = -(1<<63)
I64_MAX = (1<<63)-1
PRELUDE = [
    "mod sorted_values;", "use crate::sorted_values::SortedValues;",
    "use crate::sorted_values::lower_bound;", "use crate::sorted_values::upper_bound;",
    "use crate::sorted_values::equal_range;", "use crate::sorted_values::try_insert;",
    "use crate::sorted_values::into_values;",
    "use crate::sorted_values::try_remove;", "use crate::sorted_values::after_remove;",
    "use crate::sorted_values::count_matches;", "",
]


def array(values):
    return "["+",".join(map(str,values))+"]"


def constructor(ty,n,physical,used):
    return f"new SortedValues<{ty},const {n}> {{ cells:{array(physical)}, used:{used} }}"


def emit(index,ty,physical,used,needle,remove_index):
    n = len(physical)
    active = physical[:used]
    assert active == sorted(active) and used <= n
    lower = bisect_left(active,needle)
    upper = bisect_right(active,needle)
    if used < n:
        # Reconstruct the complete backing from independent list insertion;
        # every cell after the new logical end remains the old initialized cell.
        updated = [*physical[:lower],needle,*physical[lower:used],*physical[used+1:]]
        new_used = used+1
        assert updated[:new_used] == sorted(active+[needle]) and len(updated) == n
    else:
        updated = physical.copy()
        new_used = used
    q = f"q{index}"
    result = f"result{index}"
    match = f"range{index}"
    specialize = f"::<{ty},const {n}>"
    lines = [
        f"    let {q} = {constructor(ty,n,physical,used)};",
        f"    assert(lower_bound{specialize}({q},{needle}) == {lower});",
        f"    assert(upper_bound{specialize}({q},{needle}) == {upper});",
        f"    let {match} = equal_range{specialize}({q},{needle});",
        f"    assert({match}.first == {lower} && {match}.past == {upper});",
        f"    let counted{index} = count_matches{specialize}({q},{needle});",
        f"    assert(counted{index}.first == {lower} && counted{index}.past == {upper} && "
        f"counted{index}.count == {active.count(needle)});",
        f"    let {result} = try_insert{specialize}({q},{needle});",
        f"    assert({result}.accepted == {str(used<n).lower()});",
        f"    assert({result}.position == {lower} && {result}.state.used == {new_used});",
        f"    let converted{index} = into_values{specialize}({result});",
        f"    assert(converted{index}.used == {new_used});",
    ]
    for pos,value in enumerate(updated):
        lines.append(f"    assert({result}.state.cells[{pos}] == {value} && "
                     f"converted{index}.cells[{pos}] == {value});")
    if remove_index is not None:
        # Python list pop determines the logical new prefix and returned value;
        # concatenate the old physical suffix starting at the new logical end.
        # This includes the old last active cell (not zeroed on removal).
        remaining = active.copy()
        success = remove_index < used
        previous = remaining.pop(remove_index) if success else needle
        after = [*remaining,*physical[len(remaining):]]
        assert len(after) == n
        lines.extend([
            f"    let removed{index} = try_remove{specialize}({q},{remove_index},{needle});",
            f"    assert(removed{index}.removed == {str(success).lower()} && "
            f"removed{index}.previous == {previous});",
            f"    assert(removed{index}.state.used == {len(remaining)});",
            f"    let next{index} = after_remove{specialize}(removed{index});",
            f"    assert(next{index}.used == {len(remaining)});",
        ])
        for pos,value in enumerate(after):
            lines.append(f"    assert(removed{index}.state.cells[{pos}] == {value} && "
                         f"next{index}.cells[{pos}] == {value});")
    # Earlier by-value snapshots remain exact, including inactive cells.
    for pos,value in enumerate(physical):
        lines.append(f"    assert({q}.cells[{pos}] == {value});")
    return lines


def cases():
    result = []
    # Exhaust all nondecreasing small prefixes including duplicates.
    # Inactive cells deliberately violate the active-prefix ordering.
    for n in range(4):
        for used in range(n+1):
            for active in combinations_with_replacement((-1,0,1),used):
                physical = [*active,*(-80+7*i for i in range(used,n))]
                for pos,needle in enumerate((-2,-1,0,1,2)):
                    # Cover each active index, index == used, and u64::MAX
                    # once per descriptor without a second Cartesian product.
                    remove_index = U64_MAX if pos == 4 else pos if pos <= used else None
                    result.append(("i16",physical,used,needle,remove_index))
    return result


def extrema():
    return [
        ("i64",[I64_MIN,0,I64_MAX,-7],2,I64_MAX,0),
        ("i64",[I64_MIN,0,I64_MAX,-7],2,I64_MIN,1),
        ("i64",[I64_MIN,0,I64_MAX,I64_MAX],4,I64_MAX,2),
        ("i64",[I64_MIN,0,I64_MAX,I64_MAX],4,I64_MIN,U64_MAX),
        ("i64",[],0,I64_MIN,0),
        ("u64",[0,U64_MAX,0,7],1,U64_MAX,1),
        ("u64",[0,U64_MAX,0,7],2,U64_MAX,1),
        ("u64",[0,0,U64_MAX,U64_MAX],4,U64_MAX,0),
        ("u16",[0,17,17,65535,0,2,1,0],4,17,1),
        ("u16",[0,17,17,65535,0,2,1,0],4,65535,4),
        ("u16",[0,0,1,1,3,3,65535,65535],8,1,3),
        ("u16",[0,0,1,1,3,3,65535,65535],8,65535,7),
    ]


def emit_client(path, inputs):
    lines = PRELUDE.copy()
    groups = []
    for base in range(0,len(inputs),4):
        chunk = inputs[base:base+4]
        name = f"cases_{len(groups)}"
        groups.append((name,len(chunk)))
        lines.extend(["#[verified]","#[total]",f"fn {name}() -> u64",
                      f"    ensures {{ result == {len(chunk)} }}","{"])
        for i,params in enumerate(chunk):
            lines.extend(emit(i,*params))
        lines.extend([f"    return {len(chunk)};","}",""])
    aggregators = []
    for base in range(0,len(groups),8):
        chunk = groups[base:base+8]
        name = f"group_{len(aggregators)}"
        count = sum(n for _,n in chunk)
        aggregators.append(name)
        calls = " + ".join(f"{n}()" for n,_ in chunk)
        lines.extend(["#[verified]","#[total]",f"fn {name}() -> u64",
                      f"    ensures {{ result == {count} }}","{",f"    return {calls};","}",""])
    lines.extend(["#[verified]","#[total]","fn main() -> u64",
                  f"    ensures {{ result == {len(inputs)} }}",
                  "{","    return "+" + ".join(f"{n}()" for n in aggregators)+";","}",""])
    path.write_text("\n".join(lines),encoding="utf-8")


def negative(path, body):
    path.write_text("\n".join([*PRELUDE,"#[verified]","#[total]",
                              "fn main() -> u64 {",*body,"    return 0;","}",""]),encoding="utf-8")


def main():
    directory = Path(sys.argv[1])
    small = cases()
    edges = extrema()
    emit_client(directory/"sorted_small_cases.rb",small)
    emit_client(directory/"sorted_extrema_cases.rb",edges)
    malformed = {
        "negative_sorted_order": [
            f"    let q = {constructor('i16',3,[2,1,0],2)};",
            "    let pos:u64 = lower_bound::<i16,const 3>(q,1);",
        ],
        "negative_sorted_count": [
            f"    let q = {constructor('i16',2,[1,2],3)};",
            "    let pos:u64 = upper_bound::<i16,const 2>(q,1);",
        ],
        "negative_sorted_duplicate": [
            f"    let q = {constructor('i16',3,[1,1,7],2)};",
            "    let matched = equal_range::<i16,const 3>(q,1);",
            "    assert(matched.first == 1);",
        ],
        "negative_sorted_full": [
            f"    let q = {constructor('i16',2,[1,2],2)};",
            "    let outcome = try_insert::<i16,const 2>(q,0);",
            "    assert(outcome.accepted);",
        ],
        "negative_sorted_inactive_frame": [
            f"    let q = {constructor('i16',3,[1,55,77],1)};",
            "    let outcome = try_insert::<i16,const 3>(q,0);",
            "    assert(outcome.state.cells[2] == 1);",
        ],
        "negative_sorted_shift": [
            f"    let q = {constructor('i16',4,[1,3,77,88],2)};",
            "    let outcome = try_insert::<i16,const 4>(q,2);",
            "    assert(outcome.state.cells[2] == 77);",
        ],
        "negative_sorted_count_matches": [
            f"    let q = {constructor('i16',3,[1,1,1],2)};",
            "    let counted = count_matches::<i16,const 3>(q,1);",
            "    assert(counted.count == 3);",
        ],
        "negative_sorted_remove_previous": [
            f"    let q = {constructor('i16',3,[-5,7,9],3)};",
            "    let outcome = try_remove::<i16,const 3>(q,1,0);",
            "    assert(outcome.previous == 9);",
        ],
        "negative_sorted_remove_absent": [
            f"    let q = {constructor('i16',2,[1,2],1)};",
            f"    let outcome = try_remove::<i16,const 2>(q,{U64_MAX},-1);",
            "    assert(outcome.removed);",
        ],
        "negative_sorted_remove_shift": [
            f"    let q = {constructor('i16',4,[-1,2,3,77],3)};",
            "    let outcome = try_remove::<i16,const 4>(q,0,0);",
            "    assert(outcome.state.cells[0] == -1);",
        ],
        "negative_sorted_remove_frame": [
            f"    let q = {constructor('i16',3,[-1,2,77],2)};",
            "    let outcome = try_remove::<i16,const 3>(q,1,0);",
            "    assert(outcome.state.cells[1] == 0);",
        ],
        "negative_sorted_capacity": [
            f"    let q = {constructor('i16',9,[0]*9,0)};",
            "    let pos:u64 = lower_bound::<i16,const 9>(q,0);",
        ],
    }
    malformed.update({
        "negative_sorted_method_order": [
            f"    let q:SortedValues<i16,const 3> = {constructor('i16',3,[2,1,0],2)};",
            "    let matched = q.count_matches(1);",
        ],
        "negative_sorted_method_count": [
            f"    let q:SortedValues<i16,const 3> = {constructor('i16',3,[1,1,1],2)};",
            "    let matched = q.count_matches(1);",
            "    assert(matched.count == 3);",
        ],
    })
    for name,body in malformed.items():
        negative(directory/f"{name}.rb",body)
    removes = sum(case[-1] is not None for case in [*small,*edges])
    print(f"Generated {len(small)} small descriptor/search/insert/count cases and {len(edges)} extrema/bound cases, "
          f"{removes} removal cases within the same corpus, {len(malformed)} negative clients")


if __name__ == "__main__":
    main()
