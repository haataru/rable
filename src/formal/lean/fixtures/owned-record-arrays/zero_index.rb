struct State{data:[i64;0],other:i64}
#[verified]
fn main()->i64 {
    let mut s:State=new State{data:[],other:1};
    s.data[0]=7;
    return s.other;
}
