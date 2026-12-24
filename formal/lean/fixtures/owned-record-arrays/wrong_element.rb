struct State{data:[u16;2]}
fn main()->i64 {
    let mut s:State=new State{data:[1,2]};
    s.data[0]=true;
    return 0;
}
