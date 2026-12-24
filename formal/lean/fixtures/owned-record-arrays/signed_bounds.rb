struct State{data:[i64;2]}
#[verified] #[total]
fn bad(input:State,i:i64)->State
    requires {i == -1}
{
    let mut s=input;
    s.data[i]=7;
    return s;
}
fn main()->i64 {return 0;}
