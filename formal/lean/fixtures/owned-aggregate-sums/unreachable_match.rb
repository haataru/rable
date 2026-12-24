enum R{A(u64),B([u64;1])}
fn main()->u64 {
    let r=R::A(42);
    match r {
        R::A(v)=>{return v;},
        R::B(a)=>{return a[0];},
    }
}
