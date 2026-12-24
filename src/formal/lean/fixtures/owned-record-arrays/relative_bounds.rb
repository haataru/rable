struct Inner{data:[i64;2]}
struct State{before:i64,inner:Inner,after:i64}
#[verified] #[total]
fn bad(input:State,i:u64)->State
    requires {i==2}
{
    let mut s=input;
    s.inner.data[i]=7;
    return s;
}
fn main()->i64 {return 0;}
