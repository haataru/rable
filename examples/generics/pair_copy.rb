struct Pair<A, B> { left: A, right: B }

// Valid unused parameter and template: no runtime representation is generated
// until a concrete instance is used.
struct Marker<T> { active: bool }

#[verified]
#[total]
fn shifted(p: Pair<i16, bool>, dx: i16) -> Pair<i16, bool>
    requires { -100 <= p.left && p.left <= 100 }
    requires { -100 <= dx && dx <= 100 }
    ensures { result.left == old(p).left + dx }
    ensures { result.right == old(p).right }
{
    return new Pair<i16, bool> { right: p.right, left: p.left + dx };
}

#[verified]
fn main() -> i16
    ensures { result == 19 }
{
    let original: Pair<i16, bool> = new Pair<i16, bool> { left: 5, right: true };
    let mut first: Pair<i16, bool> = shifted(original, 1);
    let second: Pair<i16, bool> = shifted(original, 2);
    first = new Pair<i16, bool> { right: false, left: 3 };
    let third: i16 = shifted(original, 4).left;
    if second.right && !first.right {
        return first.left + second.left + third;
    } else {
        return 0;
    }
}
