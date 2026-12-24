struct Child{x:i64}
struct State{child:Child}
fn main()->i64 {
    new State{child:new Child{x:1}}.child.x=2;
    return 0;
}
