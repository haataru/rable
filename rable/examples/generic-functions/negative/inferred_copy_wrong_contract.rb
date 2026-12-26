struct A{x:u64}
#[verified]
#[total]
fn wrong<T>(x:T)->u64 ensures { result==4 } { return 5; }
#[verified]
fn main()->u64 {
    let a:A=new A{x:1};
    return wrong(a);
}
