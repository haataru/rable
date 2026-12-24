struct Pair<A, B> { left: A, right: B }
struct Box<T> { value: T }

#[verified]
#[total]
fn pack(p: Pair<u64, i8>) -> Box<i8>
    ensures { result.value == old(p).right }
{
    return new Box<i8> { value: p.right };
}

#[verified]
#[total]
fn active(p: Pair<bool, u32>) -> u32
    ensures { !p.left || result == p.right }
    ensures { p.left || result == 0 }
{
    if p.left { return p.right; } else { return 0; }
}

#[verified]
fn main() -> i8
    ensures { result == -7 }
{
    let p: Pair<u64, i8> = new Pair<u64, i8> { right: -7, left: 18446744073709551615 };
    let q: Pair<bool, u32> = new Pair<bool, u32> { left: true, right: 4294967295 };
    if active(q) == 4294967295 && p.left == 18446744073709551615 {
        return pack(p).value;
    } else {
        return 0;
    }
}
