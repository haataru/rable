struct TokenSpan{bytes:[u8;2],idx:u64}
#[verified]
#[total]
fn get<T,const N:u64>(bytes:[T;N],idx:u64)->T
    requires{idx<N}
    ensures{result==old(bytes)[idx]}
{return bytes[idx];}
#[verified]
fn main()->u8 {
    let span=new TokenSpan{bytes:[1,2],idx:2};
    return get(span.bytes,span.idx);
}
