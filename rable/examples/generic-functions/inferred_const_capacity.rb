struct Box<T>{value:T}
const NINE:u64=9;

#[verified]
#[total]
fn capacity<T,const N:u64>(data:[T;N])->u64 ensures{result==N}
{return N;}

#[verified]
#[total]
fn fixed<const N:u64>(data:[u8;N])->u64 ensures{result==N}
{return N;}

#[verified]
#[total]
fn first<T,const N:u64>(data:[Box<T>;N])->T
    requires{N>0}
    ensures{result==old(data)[0].value}
{return data[0].value;}

#[verified]
#[total]
fn main()->u64 ensures{result==42} {
    let input:[i16;NINE]=[0,0,0,0,0,0,0,0,0];
    let no_data:[u8;0]=[];
    let values:[Box<u64>;2]=[new Box<u64>{value:33},new Box<u64>{value:0}];
    return capacity(input)+fixed(no_data)+first(values);
}
