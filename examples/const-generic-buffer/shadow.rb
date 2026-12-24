mod config;
mod types;
use crate::config::CAP as N;
use crate::types::Buffer as B;
use crate::types::Buffer as Alias;

#[verified]
#[total]
fn main() -> u16
    ensures { result == 42 }
{
    let mut x:B<u16,const N> = new Alias<u16,const 4> {
        data:[1,42,3,4],head:0,count:4
    };
    let N:u64 = 0;
    // Explicit const arguments resolve the imported constant, not the
    // shadowing runtime binding. Import aliases preserve nominal identity.
    let saved:Alias<u16,const N> = x;
    x.data[1] = 0;
    assert(N == 0);
    return saved.data[1];
}
