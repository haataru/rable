struct State{data:[i64;2]}
fn main()->i64 {
    let s:State=new State{data:[1,2]};
    s.data[0]=7;
    return 0;
}
