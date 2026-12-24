use crate::config::CAP;
use crate::state::Handle;
use crate::state::Arena;
use crate::state::Mutation;
use crate::variants::Result;
use crate::variants::Option;
use crate::operations::empty;
use crate::operations::allocate;
use crate::operations::reserve;
use crate::operations::write;
use crate::operations::read;
use crate::operations::release;

#[verified]
#[total]
pub fn exercise(first:u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    let initial:Arena<const CAP> = empty(1);
    let allocation:Result<Handle,bool> = allocate(initial);
    assert(is_variant(allocation,Result::<Handle,bool>::Ok));
    let h:Handle = payload(allocation,Result::<Handle,bool>::Ok,0);
    assert(h.arena_id == 1 && h.index == 0 && h.generation == 1);
    let reserved:Mutation = reserve(initial,h);
    assert(reserved.accepted);
    let uninitialized:Option<u16> = read(reserved.state,h);
    assert(is_variant(uninitialized,Option::<u16>::None));
    let duplicate:Mutation = reserve(reserved.state,h);
    assert(!duplicate.accepted);
    let written:Mutation = write(duplicate.state,h,first);
    assert(written.accepted);
    let saved:Arena<const CAP> = written.state;
    let second:Result<Handle,bool> = allocate(written.state);
    assert(is_variant(second,Result::<Handle,bool>::Ok));
    let h2:Handle = payload(second,Result::<Handle,bool>::Ok,0);
    assert(h2.index == 1 && h2.generation == 1);
    let full:Mutation = reserve(written.state,h2);
    assert(full.accepted);
    let exhausted:Result<Handle,bool> = allocate(full.state);
    assert(is_variant(exhausted,Result::<Handle,bool>::Err));
    let written2:Mutation = write(full.state,h2,41);
    assert(written2.accepted);
    let released:Mutation = release(written2.state,h);
    assert(released.accepted);
    let twice:Mutation = release(released.state,h);
    assert(!twice.accepted);
    let stale_write:Mutation = write(twice.state,h,99);
    assert(!stale_write.accepted);
    let replacement:Result<Handle,bool> = allocate(stale_write.state);
    assert(is_variant(replacement,Result::<Handle,bool>::Ok));
    let h3:Handle = payload(replacement,Result::<Handle,bool>::Ok,0);
    assert(h3.index == 0 && h3.generation == 2);
    let reallocated:Mutation = reserve(stale_write.state,h3);
    assert(reallocated.accepted);
    assert(is_variant(read(reallocated.state,h3),Option::<u16>::None));
    assert(is_variant(read(reallocated.state,h),Option::<u16>::None));
    let rewritten:Mutation = write(reallocated.state,h3,99);
    assert(rewritten.accepted);
    let stale_release:Mutation = release(rewritten.state,h);
    assert(!stale_release.accepted);
    let out:Handle = new Handle { arena_id:1,index:CAP,generation:1 };
    assert(is_variant(read(stale_release.state,out),Option::<u16>::None));
    let bad_write:Mutation = write(stale_release.state,out,0);
    assert(!bad_write.accepted);
    let other:Option<u16> = read(bad_write.state,h2);
    assert(is_variant(other,Option::<u16>::Some));
    assert(payload(other,Option::<u16>::Some,0) == 41);
    let current:Option<u16> = read(bad_write.state,h3);
    assert(is_variant(current,Option::<u16>::Some));
    assert(payload(current,Option::<u16>::Some,0) == 99);
    let old_read:Option<u16> = read(saved,h);
    assert(is_variant(old_read,Option::<u16>::Some));
    return cast::<u64>(payload(old_read,Option::<u16>::Some,0)) +
           cast::<u64>(payload(other,Option::<u16>::Some,0));
}

// Explicit distinct identities; there is no global generation/identity service.
#[verified]
#[total]
pub fn separate() -> bool
    ensures { result }
{
    let a:Arena<const CAP> = empty(1);
    let b:Arena<const CAP> = empty(2);
    let ah:Result<Handle,bool> = allocate(a);
    let bh:Result<Handle,bool> = allocate(b);
    assert(is_variant(ah,Result::<Handle,bool>::Ok));
    assert(is_variant(bh,Result::<Handle,bool>::Ok));
    let h:Handle = payload(ah,Result::<Handle,bool>::Ok,0);
    let j:Handle = payload(bh,Result::<Handle,bool>::Ok,0);
    assert(h.index == j.index && h.generation == j.generation && h.arena_id != j.arena_id);
    let wrong_reserve:Mutation = reserve(b,h);
    assert(!wrong_reserve.accepted);
    let own_reserve:Mutation = reserve(wrong_reserve.state,j);
    assert(own_reserve.accepted);
    let own_write:Mutation = write(own_reserve.state,j,42);
    assert(own_write.accepted);
    let wrong_write:Mutation = write(own_write.state,h,0);
    assert(!wrong_write.accepted);
    let wrong_release:Mutation = release(wrong_write.state,h);
    assert(!wrong_release.accepted);
    assert(is_variant(read(wrong_release.state,h),Option::<u16>::None));
    let own_read:Option<u16> = read(wrong_release.state,j);
    return is_variant(own_read,Option::<u16>::Some) && payload(own_read,Option::<u16>::Some,0) == 42;
}
