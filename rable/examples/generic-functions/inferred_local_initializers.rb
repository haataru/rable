struct Box<T>{value:T}
const TWO:u64=2;

#[verified]
#[total]
fn same<T>(v:T)->T ensures{result==old(v)} {return v;}
#[verified]
#[total]
fn unpack<T>(v:Box<T>)->T ensures{result==old(v).value} {return v.value;}
#[verified]
#[total]
fn count<T,const N:u64>(v:[T;N])->u64 ensures{result==N} {return N;}

#[verified]
#[total]
fn main()->u64 ensures{result==42} {
    let flag=true;
    let v=cast::<u64>(10);
    let packet=new Box<u64>{value:30};
    let copy=packet;
    let buffer:[u8;TWO]=[0,0];
    let alias=buffer;
    if same(flag) {return same(v)+unpack(copy)+count(alias);}
    return 0;
}
