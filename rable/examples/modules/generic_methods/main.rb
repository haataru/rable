mod buffer;
use crate::buffer::Buffer as Pair;
use crate::buffer::CAP as WIDTH;

#[verified]
#[total]
fn read<Element,const Length:u64>(p:Pair<Element,const Length>, i:u64) -> Element
    requires { i < Length }
    ensures { result == old(p).data[i] }
{
    return p.at(i);
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 298 }
{
    let mut p:Pair<u64,const WIDTH> = new Pair<u64,const 2>{data:[42,256]};
    let saved:Pair<u64,const WIDTH> = p;
    p.data[0] = 0;
    return saved.first() + read::<u64,const WIDTH>(p, 1);
}
