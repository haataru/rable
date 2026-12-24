struct Pair<A,B> {left:A, right:B}

#[verified] #[total]
fn swap<A,B>(p:Pair<A,B>)->Pair<B,A>
    ensures {result.left == old(p).right}
    ensures {result.right == old(p).left}
{
    return new Pair<B,A> {right:p.left, left:p.right};
}

#[verified]
fn main()->i64 ensures {result == 7} {
    let p = new Pair<i16,bool> {left:7,right:true};
    let q = swap::<i16,bool>(p);
    assert(q.left);
    return cast::<i64>(q.right);
}
