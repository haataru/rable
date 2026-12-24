struct State{data:[i64;2]}
fn main()->i64 {
    let mut s:State=new State{data:[1,2]};
    s.data=[1];
    return 0;
}
