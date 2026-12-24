enum Reply{Ready([u64;1])}
fn f(r:Reply) {
    match r {
        Reply::Ready(a)=>{a[0]=42;},
    }
}
fn main()->u64 {return 0;}
