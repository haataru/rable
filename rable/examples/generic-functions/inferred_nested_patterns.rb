struct Box<T>{value:T}
struct Marker{valid:bool}
struct Pair<A,B>{a:A,b:B}
const CAP:u64=2;

#[verified]
#[total]
fn unpack<T>(x:Box<Box<T>>)->T ensures {result==old(x).value.value}
{return x.value.value;}

#[verified]
#[total]
fn first<T>(a:[Box<T>;2])->T ensures {result==old(a)[0].value}
{return a[0].value;}

#[verified]
#[total]
fn marked<T>(x:Pair<Box<T>,Marker>)->T ensures {result==old(x).a.value}
{return x.a.value;}

#[verified]
#[total]
fn main()->u64 ensures {result==42} {
    let raw:Box<u64>=new Box<u64>{value:10};
    let nested:Box<Box<u64>>=new Box<Box<u64>>{value:raw};
    let readings:[Box<u64>;CAP]=[new Box<u64>{value:20},raw];
    let packet:Pair<Box<u64>,Marker>=new Pair<Box<u64>,Marker>{
        a:new Box<u64>{value:12},b:new Marker{valid:true}};
    return unpack(nested)+first(readings)+marked(packet);
}
