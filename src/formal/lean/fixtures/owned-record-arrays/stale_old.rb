struct Inner{data:[i64;2]}
struct State{inner:Inner,other:i64}
#[verified] #[total]
fn wrong(input:State)->State
    requires {input.inner.data[1]==30}
    ensures {result.inner.data[1]==old(input).inner.data[1]}
{
    let mut s=input;
    s.inner.data[1]=9;
    return s;
}
fn main()->i64 {return 0;}
