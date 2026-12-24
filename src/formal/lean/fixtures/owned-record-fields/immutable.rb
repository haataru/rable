struct Child{x:i64}
struct State{child:Child}
fn main()->i64 {
    let s=new State{child:new Child{x:1}};
    s.child.x=2;
    return s.child.x;
}
