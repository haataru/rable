struct Child{x:i64}
struct State{child:Child}
#[total] fn change(mut s:State)->State {
    s.child.x=2;
    return s;
}
fn main()->i64 {return 0;}
