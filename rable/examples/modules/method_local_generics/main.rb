mod sample;
use crate::sample::Sample as Reading;

#[total]
fn fallback<A,B,const C:u64>(sample:Reading<A,const C>,value:B)->B
    ensures { result == old(value) }
{ return sample.fallback::<B>(value); }

#[total]
fn main()->u64
    ensures { result == 298 }
{
    let sample:Reading<u8,const 16> = new Reading<u8,const 16>{value:7};
    if fallback::<u8,bool,const 16>(sample,true) {
        return sample.fallback::<u64>(282) + sample.capacity::<bool>(false);
    }
    return 0;
}
