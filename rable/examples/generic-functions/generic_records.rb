struct Box<T> { value: T }
struct Pair<A, B> { left: A, right: B }

#[verified]
#[total]
fn make<T>(x: T) -> Box<T>
    ensures { result.value == old(x) }
{
    return new Box<T> { value: x };
}

#[verified]
#[total]
fn swap<A, B>(p: Pair<A, B>) -> Pair<B, A>
    ensures { result.left == old(p).right }
    ensures { result.right == old(p).left }
{
    return new Pair<B, A> { right: p.left, left: p.right };
}

#[verified]
fn main() -> i16
    ensures { result == 42 }
{
    let first: Pair<bool, i16> = new Pair<bool, i16> { left: true, right: 42 };
    let second: Pair<i16, bool> = swap::<bool, i16>(first);
    let result_box: Box<i16> = make::<i16>(second.left);
    if second.right && first.left {
        return result_box.value;
    } else {
        return 0;
    }
}
