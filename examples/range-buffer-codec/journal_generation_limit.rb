mod format;
mod codec;
mod journal_state;
mod journal;
use crate::format::LEN;
use crate::format::Reading;
use crate::format::Result;
use crate::codec::encode;
use crate::journal_state::Slot;
use crate::journal_state::Handle;
use crate::journal_state::Journal;
use crate::journal_state::AppendOutcome;
use crate::journal_state::InvalidateOutcome;
use crate::journal::append;
use crate::journal::read;
use crate::journal::invalidate;

#[verified]
#[total]
fn main()->u16
    ensures { result == 65535 }
{
    let exhausted:Slot = new Slot { live:false,initialized:false,generation:65535,
        record:new Reading { value:0,flags:0 } };
    let last:Slot = new Slot { live:false,initialized:false,generation:65534,
        record:new Reading { value:0,flags:0 } };
    let j:Journal = new Journal { identity:9,slots:[exhausted,last] };
    let bytes:[u8;LEN] = encode(new Reading { value:65535,flags:7 });
    let last_append:AppendOutcome = append(j,&bytes[0..LEN]);
    assert(last_append.accepted && last_append.handle.index == 1 && last_append.handle.generation == 65535);
    let value:Result<Reading,bool> = read(last_append.state,last_append.handle);
    assert(is_variant(value,Result::<Reading,bool>::Ok));
    let removed:InvalidateOutcome = invalidate(last_append.state,last_append.handle);
    assert(removed.accepted);
    let rejected:AppendOutcome = append(removed.state,&bytes[0..LEN]);
    assert(!rejected.accepted && rejected.format_valid && !rejected.available);
    assert(rejected.state.slots[0].generation == 65535 && rejected.state.slots[1].generation == 65535);
    assert(!rejected.state.slots[1].live && !rejected.state.slots[1].initialized);
    let h:Handle = new Handle { journal_id:9,index:0,generation:1 };
    let uninitialized:Slot = new Slot { live:true,initialized:false,generation:1,
        record:new Reading { value:42,flags:1 } };
    let fabricated:Journal = new Journal { identity:9,slots:[uninitialized,exhausted] };
    assert(is_variant(read(fabricated,h),Result::<Reading,bool>::Err));
    let invalid_flags:Slot = new Slot { live:true,initialized:true,generation:1,
        record:new Reading { value:42,flags:8 } };
    let malformed:Journal = new Journal { identity:9,slots:[invalid_flags,exhausted] };
    assert(is_variant(read(malformed,h),Result::<Reading,bool>::Err));
    return payload(value,Result::<Reading,bool>::Ok,0).value;
}
