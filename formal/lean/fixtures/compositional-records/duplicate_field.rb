struct Child { left:i64, right:i64 }
struct Outer { child:Child }
fn main()->i64 {
    let v = new Outer{child:new Child{left:1,left:2,right:3}};
    return v.child.left;
}
