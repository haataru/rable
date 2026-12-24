use crate::format::LEN;
use crate::format::Reading;
use crate::format::Result;
use crate::codec::encode;
use crate::journal_state::CAP;
use crate::journal_state::Journal;
use crate::journal_state::Handle;
use crate::journal_state::AppendOutcome;
use crate::journal_state::InvalidateOutcome;
use crate::journal::empty;
use crate::journal::append;
use crate::journal::read;
use crate::journal::invalidate;

#[verified]
#[total]
pub fn exercise(r:Reading)->u64
    requires { r.flags <= 7 }
    ensures { result == cast::<u64>(old(r).value)*256 + cast::<u64>(old(r).flags) }
{
    let initial:Journal = empty(5);
    let bytes:[u8;LEN] = encode(r);
    let h0:Handle = new Handle { journal_id:5,index:0,generation:0 };
    assert(is_variant(read(initial,h0),Result::<Reading,bool>::Err));
    let short:AppendOutcome = append(initial,&bytes[0..6]);
    assert(!short.accepted && !short.format_valid && short.available);
    let mut corrupt:[u8;LEN] = bytes;
    corrupt[5] = 0;
    corrupt[6] = 0;
    let bad:AppendOutcome = append(short.state,&corrupt[0..LEN]);
    assert(!bad.accepted && !bad.format_valid && bad.available);
    let a:AppendOutcome = append(bad.state,&bytes[0..LEN]);
    assert(a.format_valid && a.available);
    assert(a.accepted && a.handle.index == 0 && a.handle.generation == 1);
    let snapshot:Journal = a.state;
    let other_bytes:[u8;LEN] = encode(new Reading { value:42,flags:1 });
    let b:AppendOutcome = append(a.state,&other_bytes[0..LEN]);
    assert(b.accepted && b.handle.index == 1 && b.handle.generation == 1);
    let full:AppendOutcome = append(b.state,&bytes[0..LEN]);
    assert(!full.accepted && full.format_valid && !full.available && full.handle.index == CAP);
    let removed:InvalidateOutcome = invalidate(full.state,a.handle);
    assert(removed.accepted && !removed.state.slots[0].initialized);
    let twice:InvalidateOutcome = invalidate(removed.state,a.handle);
    assert(!twice.accepted);
    let replacement:AppendOutcome = append(twice.state,&other_bytes[0..LEN]);
    assert(replacement.accepted && replacement.handle.index == 0 && replacement.handle.generation == 2);
    assert(is_variant(read(replacement.state,a.handle),Result::<Reading,bool>::Err));
    let stale:InvalidateOutcome = invalidate(replacement.state,a.handle);
    assert(!stale.accepted);
    let out:Handle = new Handle { journal_id:5,index:CAP,generation:1 };
    assert(is_variant(read(stale.state,out),Result::<Reading,bool>::Err));
    let invalid:InvalidateOutcome = invalidate(stale.state,out);
    assert(!invalid.accepted);
    let other:Result<Reading,bool> = read(invalid.state,b.handle);
    assert(is_variant(other,Result::<Reading,bool>::Ok));
    assert(payload(other,Result::<Reading,bool>::Ok,0).value == 42 &&
           payload(other,Result::<Reading,bool>::Ok,0).flags == 1);
    let previous:Result<Reading,bool> = read(snapshot,a.handle);
    assert(is_variant(previous,Result::<Reading,bool>::Ok));
    let value:Reading = payload(previous,Result::<Reading,bool>::Ok,0);
    return cast::<u64>(value.value)*256 + cast::<u64>(value.flags);
}

#[verified]
#[total]
pub fn separate()->bool
    ensures { result }
{
    let a:Journal = empty(7);
    let b:Journal = empty(8);
    let bytes:[u8;LEN] = encode(new Reading { value:42,flags:1 });
    let first:AppendOutcome = append(a,&bytes[0..LEN]);
    let second:AppendOutcome = append(b,&bytes[0..LEN]);
    assert(first.accepted && second.accepted);
    assert(first.handle.index == second.handle.index &&
           first.handle.generation == second.handle.generation &&
           first.handle.journal_id != second.handle.journal_id);
    assert(is_variant(read(second.state,first.handle),Result::<Reading,bool>::Err));
    let wrong:InvalidateOutcome = invalidate(second.state,first.handle);
    assert(!wrong.accepted);
    let own:Result<Reading,bool> = read(wrong.state,second.handle);
    return is_variant(own,Result::<Reading,bool>::Ok) &&
           payload(own,Result::<Reading,bool>::Ok,0).value == 42;
}
