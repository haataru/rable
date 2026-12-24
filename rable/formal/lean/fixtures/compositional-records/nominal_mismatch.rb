struct A { value:i64 }
struct B { value:i64 }
struct Parent { child:A }
fn main()->i64 {
    let p:Parent = new Parent{child:new B{value:1}};
    return p.child.value;
}
