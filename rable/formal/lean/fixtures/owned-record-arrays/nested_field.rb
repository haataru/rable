struct Inner{data:[i64;2]}
struct State{before:i64,inner:Inner,after:i64}
#[verified]
fn main()->i64 ensures {result==79} {
    let mut s:State=new State{before:10,inner:new Inner{data:[20,30]},after:40};
    let saved:[i64;2]=s.inner.data;
    let i:u64=1;
    s.inner.data[i]=9;
    assert(saved[1]==30 && s.inner.data.len()==2);
    return s.before+s.inner.data[0]+s.inner.data[1]+s.after;
}
