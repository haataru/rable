// A fixed-capacity token buffer returned by a pure parser helper.
const CAP:u64=6;
struct TokenSpan{bytes:[u8;CAP],start:u64}

#[verified]
#[total]
fn token()->TokenSpan
    ensures{result.bytes[0]==36 && result.start==0}
{return new TokenSpan{bytes:[36,0,0,0,0,0],start:0};}

#[verified]
#[total]
fn capacity<T,const N:u64>(bytes:[T;N])->u64 ensures{result==N}
{return N;}

#[verified]
#[total]
fn first<T,const N:u64>(bytes:[T;N])->T
    requires{N>0}
    ensures{result==old(bytes)[0]}
{return bytes[0];}

#[verified]
#[total]
fn main()->u64 ensures{result==42} {
    let span=token();
    let bytes=span.bytes;
    return capacity(span.bytes)+cast::<u64>(first(bytes));
}
