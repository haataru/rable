"""Independent stdlib proof inputs using Python's ordinary deque semantics."""
from collections import deque
from pathlib import Path
import sys

MAX_U64 = (1 << 64) - 1
PRELUDE = [
    "mod outcome;", "mod bounded_deque;",
    "use crate::outcome::Option;",
    "use crate::bounded_deque::BoundedDeque;",
    "use crate::bounded_deque::empty;",
    "use crate::bounded_deque::push_back;",
    "use crate::bounded_deque::push_front;",
    "use crate::bounded_deque::peek;",
    "use crate::bounded_deque::drop_front;",
    "use crate::bounded_deque::drop_back;", "",
]


def literal(value):
    return str(value).lower()


def arr(values):
    return "[" + ",".join(map(literal, values)) + "]"


def init(ty, n, data, first, used):
    return (f"new BoundedDeque<{ty},const {n}> "
            f"{{cells:{arr(data)},first:{first},used:{used}}}")


def check(name, ty, n, first, physical, expected):
    lines = [f"    assert({name}.first == {first} && {name}.used == {len(expected)});"]
    for i, x in enumerate(physical):
        lines.append(f"    assert({name}.cells[{i}] == {literal(x)});")
    # Independently inspect logical order rather than only ring indices.
    for i, x in enumerate(expected):
        lines.extend([
            f"    let item_{name}_{i} = peek::<{ty},const {n}>({name},{i});",
            f"    assert(is_variant(item_{name}_{i},Option::<{ty}>::Some));",
            f"    assert(payload(item_{name}_{i},Option::<{ty}>::Some,0) == {literal(x)});",
        ])
    for offset in sorted({len(expected), MAX_U64}):
        lines.append(f"    assert(is_variant(peek::<{ty},const {n}>({name},{offset}),Option::<{ty}>::None));")
    return lines


def case(index, ty, data, first, used, incoming):
    n = len(data)
    logical = list(data[first:]) + list(data[:first])
    logical = logical[:used]
    result = [
        "#[verified]", "#[total]", f"fn case_{index}() -> u64",
        "    ensures { result == 1 }", "{",
        (f"    let q = empty::<{ty},const {n}>({arr(data)});"
         if first == used == 0 else f"    let q = {init(ty,n,data,first,used)};"),
        *check("q", ty, n, first, data, logical),
    ]
    for operation in ("push_back", "push_front", "drop_front", "drop_back"):
        expected = deque(logical)
        # Python deque determines logical results, independently of physical
        # ring indexing; reconstruct full initialized backing from that
        # expected sequence, leaving every inactive value unchanged.
        new_first = first
        if operation == "push_back" and len(expected) < n:
            expected.append(incoming)
        elif operation == "push_front" and len(expected) < n:
            expected.appendleft(incoming)
            new_first = (first - 1) % n
        elif operation == "drop_front" and expected:
            expected.popleft()
            new_first = (first + 1) % n
        elif operation == "drop_back" and expected:
            expected.pop()
        physical = list(data)
        for i, value in enumerate(expected):
            physical[(new_first + i) % n] = value
        args = f"q,{literal(incoming)}" if operation.startswith("push") else "q"
        name = f"state_{operation}"
        result.append(f"    let {name} = {operation}::<{ty},const {n}>({args});")
        result.extend(check(name, ty, n, new_first, physical, expected))
    result.extend(["    return 1;", "}", ""])
    return result


def emit_client(path, inputs):
    lines = PRELUDE.copy()
    for i, params in enumerate(inputs):
        lines.extend(case(i, *params))
    groups = []
    for base in range(0, len(inputs), 8):
        chunk = range(base, min(base + 8, len(inputs)))
        name = f"group_{len(groups)}"
        groups.append(name)
        calls = " + ".join(f"case_{i}()" for i in chunk)
        lines.extend(["#[verified]", "#[total]", f"fn {name}() -> u64",
                      f"    ensures {{ result == {len(chunk)} }}",
                      "{", f"    return {calls};", "}", ""])
    lines.extend(["#[verified]", "#[total]", "fn main() -> u64",
                  f"    ensures {{ result == {len(inputs)} }}",
                  "{", "    return " + " + ".join(f"{n}()" for n in groups) + ";", "}", ""])
    path.write_text("\n".join(lines), encoding="utf-8")


def negative(path, body):
    path.write_text("\n".join([*PRELUDE, "#[verified]", "#[total]",
                    "fn main() -> u64 {", *body, "    return 0;", "}", ""]),
                    encoding="utf-8")


def main():
    directory = Path(sys.argv[1])
    inputs = []
    # Exhaust all valid descriptors of capacities 0..4, including every
    # wrapped partially active or full state, and all inactive stale values.
    for n in range(5):
        data = [(17 + 53*i + n) & 255 for i in range(n)]
        for first in range(max(n, 1)):
            for used in range(n + 1):
                inputs.append(("u8", data, first, used, (231-first-used) & 255))
    # Generic specialization across the zero-size, scalar and signed/unsigned
    # extrema; no fabricated default element for zero or empty.
    other = [
        ("bool", [], 0, 0, True), ("bool", [False], 0, 0, True),
        ("bool", [True], 0, 1, False), ("i64", [], 0, 0, -(1<<63)),
        ("i64", [-(1<<63), (1<<63)-1], 1, 1, 0),
        ("i64", [-(1<<63), (1<<63)-1], 0, 2, -(1<<63)),
        ("u64", [MAX_U64, 0], 1, 1, MAX_U64),
        ("u64", [MAX_U64, 0], 0, 2, 1),
    ]
    emit_client(directory / "deque_cases.rb", inputs)
    emit_client(directory / "deque_widths.rb", other)
    malformed = {
        "negative_deque_count": [
            f"    let q = {init('u8',2,[1,2],0,3)};",
            "    let next = push_back::<u8,const 2>(q,7);",
        ],
        "negative_deque_head": [
            f"    let q = {init('u8',2,[1,2],2,0)};",
            "    let next = drop_back::<u8,const 2>(q);",
        ],
        "negative_deque_zero_head": [
            f"    let q = {init('u8',0,[],1,0)};",
            "    let next = push_front::<u8,const 0>(q,7);",
        ],
        "negative_deque_inactive_peek": [
            f"    let q = {init('u8',2,[1,2],1,1)};",
            "    assert(is_variant(peek::<u8,const 2>(q,1),Option::<u8>::Some));",
        ],
        "negative_deque_full_overwrite": [
            f"    let q = {init('u8',2,[1,2],1,2)};",
            "    let next = push_front::<u8,const 2>(q,7);",
            "    assert(next.cells[0] == 7);",
        ],
        "negative_deque_wrong_order": [
            f"    let q = {init('u8',2,[1,2],1,1)};",
            "    let next = push_back::<u8,const 2>(q,7);",
            "    let item = peek::<u8,const 2>(next,0);",
            "    assert(is_variant(item,Option::<u8>::Some));",
            "    assert(payload(item,Option::<u8>::Some,0) == 7);",
        ],
        "negative_deque_drop_clears": [
            f"    let q = {init('u8',2,[1,2],1,1)};",
            "    let next = drop_front::<u8,const 2>(q);",
            "    assert(next.cells[1] == 0);",
        ],
    }
    for name, body in malformed.items():
        negative(directory / f"{name}.rb", body)
    print(f"Generated {len(inputs)} u8 and {len(other)} cross-type descriptor cases "
          f"(four transitions each), {len(malformed)} negative clients")


if __name__ == "__main__":
    main()
