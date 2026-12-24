struct PairValue {x:i64, ok:bool}

#[verified] #[total]
fn make_record(x:i64)->PairValue
    ensures {result.x == x}
    ensures {result.ok}
{
    return new PairValue {ok:true,x:x};
}

#[verified] #[total]
fn recompose(p:PairValue)->PairValue
    requires {0 <= p.x && p.x < 99}
    ensures {result.x == old(p).x + 1}
    ensures {result.ok == old(p).ok}
{
    return new PairValue {x:p.x+1,ok:p.ok};
}

#[verified] #[total]
fn copy_record(p:PairValue)->PairValue
    ensures {result.x == old(p).x}
    ensures {result.ok == old(p).ok}
{
    return p;
}

#[verified]
fn main()->i64 ensures {result == 17} {
    let a = make_record(5);
    let b = recompose(a);
    let c = copy_record(b);
    assert(b.ok);
    return a.x + b.x + c.x;
}
