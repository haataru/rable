// Exactly 32 recursively flattened scalar words, with no hidden result
// pointer because this helper returns one scalar.
struct Group { a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64 }
struct Wide { first: Group, second: Group, third: Group, last: Group }
struct Tail { a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64 }
struct WithResultSlot { first: Group, second: Group, third: Group, tail: Tail }

// 31 recursively flattened argument words plus the hidden returned-value
// slot use exactly the same private limit.
#[verified]
#[total]
fn copy(value: WithResultSlot) -> WithResultSlot
    ensures { result.first.a == old(value).first.a }
    ensures { result.tail.g == old(value).tail.g }
{
    return value;
}

#[verified]
#[total]
fn tail(value: Wide) -> u64
    ensures { result == old(value).last.h }
{
    return value.last.h;
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 18446744073709551615 }
{
    let normal: Group = new Group { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 };
    let final_group: Group = new Group { a: 9, b: 10, c: 11, d: 12, e: 13, f: 14, g: 15, h: 18446744073709551615 };
    let value: Wide = new Wide { last: final_group, third: normal, second: normal, first: normal };
    let almost: WithResultSlot = new WithResultSlot {
        first: normal,
        second: normal,
        third: normal,
        tail: new Tail { a: 20, b: 21, c: 22, d: 23, e: 24, f: 25, g: 18446744073709551615 }
    };
    let copied: WithResultSlot = copy(almost);
    assert(copied.first.a == 1);
    assert(copied.tail.g == 18446744073709551615);
    return tail(value);
}
