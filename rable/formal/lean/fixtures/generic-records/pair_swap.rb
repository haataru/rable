struct Pair<A, B> { left: A, right: B }
#[verified]
#[total]
fn swap(p: Pair<i64, bool>) -> Pair<bool, i64>
    ensures { result.left == old(p).right }
    ensures { result.right == old(p).left }
{
    return new Pair<bool, i64> { left: p.right, right: p.left };
}
#[verified]
#[total]
fn main() -> i64 ensures { result == -7 } {
    let p: Pair<i64, bool> = new Pair<i64, bool> { left: -7, right: true };
    let q: Pair<bool, i64> = swap(p);
    if q.left { return q.right; } else { return 0; }
}
