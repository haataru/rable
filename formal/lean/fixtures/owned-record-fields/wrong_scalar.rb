struct Child{x:i64}
struct State{child:Child}
fn main()->i64 {
    let mut s=new State{child:new Child{x:1}};
    s.child.x=true;
    return s.child.x;
}
