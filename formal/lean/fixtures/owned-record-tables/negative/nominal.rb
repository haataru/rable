struct A{value:u64}
struct B{value:u64}
fn main()->u64 {
    let mut a:[A;1]=[new A{value:1}];
    a[0]=new B{value:2};
    return a[0].value;
}
