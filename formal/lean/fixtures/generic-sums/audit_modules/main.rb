mod left;
mod right;
use crate::left::Reply as Left;
use crate::right::Reply as Right;

#[total]
fn wrap<Reply>(x:Reply)->Left<Reply> ensures { result==Left::<Reply>::Value(old(x)) } {
    return Left::<Reply>::Value(x);
}

fn main()->i64 ensures { result==42 } {
    let left:Left<i64> = wrap::<i64>(40);
    let right:Right<i64> = Right::<i64>::Value(2);
    assert(!is_variant(left,Left::<i64>::Empty) && !is_variant(right,Right::<i64>::Empty));
    return payload(left,Left::<i64>::Value,0)+payload(right,Right::<i64>::Value,0);
}
