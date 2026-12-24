struct Box<T>{value:T}
struct Tagged<T>{value:T, flag:bool}
struct Packet {code:i64}
struct Buffer<T,const N:u64>{data:[T;N], meta:Box<T>}

#[verified] #[total]
fn wrap<T>(x:T)->Box<T> {return new Box<T>{value:x};}

#[verified] #[total]
fn echo(x:Tagged<Box<Packet>>)->Tagged<Box<Packet>>
    ensures {result.flag==old(x).flag && result.value.value.code==old(x).value.value.code}
{ return x; }

#[verified]
fn main()->i64 {
    let v=wrap::<Packet>(new Packet{code:42});
    let tagged=new Tagged<Box<Packet>>{value:v,flag:true};
    let arr = new Box<[i64;2]>{value:[17,25]};
    let buffer=new Buffer<Packet,const 1>{data:[new Packet{code:0}],meta:v};
    if echo(tagged).flag && echo(tagged).value.value.code==42 && buffer.meta.value.code==42 {
        return arr.value[0]+arr.value[1];
    }
    return 0;
}
