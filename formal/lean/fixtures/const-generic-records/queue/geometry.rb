pub const CAP:u64=2+2;
pub const SAME:u64=CAP;
const N:u64=9;
pub struct Ring<T,const N:u64>{data:[T;N],head:u64,count:u64}
