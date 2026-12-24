struct Child { x:i64 }
struct Outer { child:Child }
#[verified] #[total]
fn wrong(p:Outer)->i64
    requires {p.child.x==1}
    ensures {result==old(p).child.x+1}
{
    return p.child.x;
}
fn main()->i64 {return 0;}
