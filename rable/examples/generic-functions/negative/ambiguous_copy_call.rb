struct A{x:u64}
struct B{x:u64}
#[total]
fn keep<T>(x:T,other:T)->T { return x; }
fn main()->u64 {
    let a:A=new A{x:1};
    let b:B=new B{x:1};
    let r=keep(a,b);
    return 0;
}
