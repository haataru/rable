use crate::format::VERSION;
use crate::format::PAYLOAD_LEN;
use crate::format::LEN;
use crate::format::Reading;
use crate::format::Result;
use crate::codec::decode;
use crate::journal_state::CAP;
use crate::journal_state::MAX_GEN;
use crate::journal_state::Slot;
use crate::journal_state::Handle;
use crate::journal_state::Journal;
use crate::journal_state::AppendOutcome;
use crate::journal_state::InvalidateOutcome;

#[verified]
#[total]
pub fn empty(identity:u16)->Journal
    ensures { result.identity == identity }
    ensures { forall k:u64 in 0..CAP {
        !result.slots[k].live && !result.slots[k].initialized &&
        result.slots[k].generation == 0 &&
        result.slots[k].record.value == 0 && result.slots[k].record.flags == 0
    } }
{
    let cell:Slot = new Slot { live:false,initialized:false,generation:0,
        record:new Reading { value:0,flags:0 } };
    return new Journal { identity:identity,slots:[cell,cell] };
}

// Every continued iteration proves the skipped slot was unavailable. The
// break carries the first available index straight to return, not the
// normal loop increment. CAP is the sentinel only after all cells skipped.
#[verified]
#[total]
fn first_available(j:Journal)->u64
    ensures { result <= CAP }
    ensures { result == CAP ||
        (!old(j).slots[result].live && old(j).slots[result].generation < MAX_GEN) }
    ensures { forall k:u64 in 0..CAP {
        k >= result || old(j).slots[k].live || old(j).slots[k].generation == MAX_GEN
    } }
{
    let mut choice:u64 = CAP;
    for i:u64 in 0..CAP
        invariant { choice == CAP }
        invariant { forall k:u64 in 0..CAP {
            k >= i || j.slots[k].live || j.slots[k].generation == MAX_GEN
        } }
    {
        let candidate:Slot = j.slots[i];
        if candidate.live { continue; }
        if candidate.generation == MAX_GEN { continue; }
        choice = i;
        break;
    }
    return choice;
}

#[verified]
#[total]
pub fn append(j:Journal,data:&[u8])->AppendOutcome
    ensures { result.state.identity == old(j).identity && result.handle.journal_id == old(j).identity }
    ensures { result.accepted == (result.format_valid && result.available) }
    ensures { result.format_valid ==
        ((*data).len() == LEN && old(*data)[0] == VERSION &&
         old(*data)[1] == PAYLOAD_LEN && old(*data)[4] <= 7 &&
         cast::<u16>(old(*data)[5]) + cast::<u16>(old(*data)[6])*256 ==
          cast::<u16>(old(*data)[0]) + cast::<u16>(old(*data)[1]) + cast::<u16>(old(*data)[2]) +
          cast::<u16>(old(*data)[3]) + cast::<u16>(old(*data)[4])) }
    ensures { result.available == (exists k:u64 in 0..CAP { !old(j).slots[k].live && old(j).slots[k].generation < MAX_GEN }) }
    ensures { result.accepted || (result.handle.index == CAP && result.handle.generation == 0) }
    ensures { !result.accepted ||
        (result.handle.index < CAP && !old(j).slots[result.handle.index].live &&
         old(j).slots[result.handle.index].generation < MAX_GEN &&
         result.handle.generation == old(j).slots[result.handle.index].generation + 1) }
    ensures { !result.accepted ||
        (result.state.slots[result.handle.index].live &&
         result.state.slots[result.handle.index].initialized &&
         result.state.slots[result.handle.index].generation == result.handle.generation) }
    ensures { !result.accepted ||
        (result.state.slots[result.handle.index].record.value ==
             cast::<u16>(old(*data)[2])*256 + cast::<u16>(old(*data)[3]) &&
         result.state.slots[result.handle.index].record.flags == old(*data)[4]) }
    ensures { !result.accepted || (forall k:u64 in 0..CAP {
        k >= result.handle.index || old(j).slots[k].live || old(j).slots[k].generation == MAX_GEN
    }) }
    ensures { forall k:u64 in 0..CAP {
        (result.accepted && k == result.handle.index) ||
        (result.state.slots[k].live == old(j).slots[k].live &&
         result.state.slots[k].initialized == old(j).slots[k].initialized &&
         result.state.slots[k].generation == old(j).slots[k].generation &&
         result.state.slots[k].record.value == old(j).slots[k].record.value &&
         result.state.slots[k].record.flags == old(j).slots[k].record.flags)
    } }
{
    let rejected:Handle = new Handle { journal_id:j.identity,index:CAP,generation:0 };
    let parsed:Result<Reading,bool> = decode(data);
    let format_valid:bool = is_variant(parsed,Result::<Reading,bool>::Ok);
    let index:u64 = first_available(j);
    let available:bool = index < CAP;
    if !format_valid || !available {
        return new AppendOutcome { state:j,handle:rejected,accepted:false,format_valid:format_valid,available:available };
    }
    let reading:Reading = payload(parsed,Result::<Reading,bool>::Ok,0);
    let generation:u16 = j.slots[index].generation + 1;
    let mut next:Journal = j;
    next.slots[index] = new Slot { live:true,initialized:true,generation:generation,record:reading };
    let h:Handle = new Handle { journal_id:j.identity,index:index,generation:generation };
    return new AppendOutcome { state:next,handle:h,accepted:true,format_valid:true,available:true };
}

#[verified]
#[total]
pub fn read(j:Journal,h:Handle)->Result<Reading,bool>
    ensures { is_variant(result,Result::<Reading,bool>::Ok) ==
        (h.journal_id == old(j).identity && h.index < CAP &&
         old(j).slots[h.index].live && old(j).slots[h.index].initialized &&
         old(j).slots[h.index].generation == h.generation &&
         old(j).slots[h.index].record.flags <= 7) }
    ensures { !is_variant(result,Result::<Reading,bool>::Ok) ||
        (payload(result,Result::<Reading,bool>::Ok,0).value == old(j).slots[h.index].record.value &&
         payload(result,Result::<Reading,bool>::Ok,0).flags == old(j).slots[h.index].record.flags) }
    ensures { !is_variant(result,Result::<Reading,bool>::Err) || payload(result,Result::<Reading,bool>::Err,0) }
{
    if h.journal_id != j.identity || h.index >= CAP {
        return Result::<Reading,bool>::Err(true);
    }
    let cell:Slot = j.slots[h.index];
    if !cell.live || !cell.initialized || cell.generation != h.generation || cell.record.flags > 7 {
        return Result::<Reading,bool>::Err(true);
    }
    return Result::<Reading,bool>::Ok(cell.record);
}

#[verified]
#[total]
pub fn invalidate(j:Journal,h:Handle)->InvalidateOutcome
    ensures { result.state.identity == old(j).identity }
    ensures { result.accepted ==
        (h.journal_id == old(j).identity && h.index < CAP &&
         old(j).slots[h.index].live && old(j).slots[h.index].generation == h.generation) }
    ensures { !result.accepted ||
        (!result.state.slots[h.index].live && !result.state.slots[h.index].initialized &&
         result.state.slots[h.index].generation == h.generation &&
         result.state.slots[h.index].record.value == 0 && result.state.slots[h.index].record.flags == 0) }
    ensures { forall k:u64 in 0..CAP {
        (result.accepted && k == h.index) ||
        (result.state.slots[k].live == old(j).slots[k].live &&
         result.state.slots[k].initialized == old(j).slots[k].initialized &&
         result.state.slots[k].generation == old(j).slots[k].generation &&
         result.state.slots[k].record.value == old(j).slots[k].record.value &&
         result.state.slots[k].record.flags == old(j).slots[k].record.flags)
    } }
{
    if h.journal_id != j.identity || h.index >= CAP {
        return new InvalidateOutcome { state:j,accepted:false };
    }
    let cell:Slot = j.slots[h.index];
    if !cell.live || cell.generation != h.generation {
        return new InvalidateOutcome { state:j,accepted:false };
    }
    let mut next:Journal = j;
    next.slots[h.index] = new Slot { live:false,initialized:false,generation:h.generation,
        record:new Reading { value:0,flags:0 } };
    return new InvalidateOutcome { state:next,accepted:true };
}
