struct Pair<A,B> { left: A, right: B }
#[verified]
#[total]
fn sum(p: Pair<i64,i64>) -> i64
    requires { 0 <= p.left && p.left <= 100 }
    requires { 0 <= p.right && p.right <= 100 }
    ensures { result == p.left + p.right }
{
    return p.left + p.right;
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    return sum(new Pair<i64,i64> { right: 12, left: 30 });
}
