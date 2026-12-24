struct PairValue {x:i64, ok:bool}

#[verified] #[total]
fn bad()->PairValue
    ensures {result.x == 1}
{
    return new PairValue {x:2,ok:true};
}

#[verified]
fn main()->i64 {return bad().x;}
