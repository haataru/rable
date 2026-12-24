struct State{data:[i64;2]}
fn main()->i64 {
    let mut s:State=new State{data:[1,2]};
    let loan=&s;
    s.data[0]=7;
    return 0;
}
