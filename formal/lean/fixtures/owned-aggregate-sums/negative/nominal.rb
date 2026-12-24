struct A{value:u64}
struct B{value:u64}
enum Reply{Ready(A)}
fn main()->u64 {
    let r=Reply::Ready(new B{value:42});
    return 0;
}
