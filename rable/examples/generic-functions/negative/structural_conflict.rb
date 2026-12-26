struct Reading<A,B>{first:A,second:B}
#[total]
fn first<T>(x:Reading<T,T>)->T { return x.first; }
fn main()->u8 {
    let x:Reading<u8,i8>=new Reading<u8,i8>{first:1,second:-1};
    return first(x);
}
