struct Box<T>{value:T}
struct Pair<A,B>{a:A,b:B}
#[total]
fn same<T>(x:Pair<Box<T>,Box<T>>)->T{return x.a.value;}
fn main()->u16 {
    let pair:Pair<Box<u16>,Box<i16>>=new Pair<Box<u16>,Box<i16>>{
        a:new Box<u16>{value:1},b:new Box<i16>{value:-1}};
    return same(pair);
}
