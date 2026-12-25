mod buffer;
use crate::buffer::Buffer as Pair;
use crate::buffer::CAP as WIDTH;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 298 }
{
    let mut p:Pair<u64,const WIDTH> = new Pair<u64,const 2>{data:[42,256]};
    let saved:Pair<u64,const WIDTH> = p;
    p.data[0] = 0;
    return saved.at(0) + p.at(1);
}
