struct PairValue {x:i64, ok:bool}

#[verified] #[total]
fn make_record(x:i64)->PairValue
    ensures {result.x == x}
    ensures {result.ok}
{
    return new PairValue {x:x,ok:true};
}

#[verified] #[total]
fn recompose(p:PairValue)->PairValue
    requires {0 <= p.x && p.x < 99}
    ensures {result.x == old(p).x + 1}
    ensures {result.ok == old(p).ok}
{
    return new PairValue {ok:p.ok,x:p.x+1};
}

#[verified]
fn main()->i64 ensures {result == 6} {
    return recompose(make_record(5)).x;
}
