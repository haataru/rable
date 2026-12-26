struct Box<T>{value:T}
struct Pair<A,B>{left:A,right:B}
const CAP:u64=2;

#[verified]
#[total]
fn unpack<T>(x:Box<T>)->T ensures { result==old(x).value }
{ return x.value; }

#[verified]
#[total]
fn head<T>(a:[T;2])->T ensures { result==old(a)[0] }
{ return a[0]; }

#[verified]
#[total]
fn left<A,B>(x:Pair<A,B>)->A ensures { result==old(x).left }
{ return x.left; }

#[verified]
#[total]
fn main()->u64 ensures { result==42 } {
    let reading:Box<u64>=new Box<u64>{value:10};
    let samples:[u64;CAP]=[20,0];
    let status:Pair<u64,i8>=new Pair<u64,i8>{left:12,right:-1};
    return unpack(reading)+head(samples)+left(status);
}
