#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(1) || result==cast::<u64>(2)} {
    let mut s:HashSet<i16> = set_empty();
    let mut p:HashSet<bool> = set_empty();
    let r:SetReserveResult = set_try_reserve(&mut s,2);
    let peer_capacity:SetReserveResult = set_try_reserve(&mut p,2);
    let first:SetInsertResult = set_insert(&mut s,cast::<i16>(-1));
    let second:SetInsertResult = set_insert(&mut s,cast::<i16>(1));
    let duplicate:SetInsertResult = set_insert(&mut s,cast::<i16>(1));
    let full:SetInsertResult = set_insert(&mut s,cast::<i16>(3));
    let absent:SetContains = set_contains(&s,cast::<i16>(3));
    let hole:SetRemove = set_remove(&mut s,cast::<i16>(-1));
    let retained:SetContains = set_contains(&s,cast::<i16>(1));
    let peer_insert:SetInsertResult = set_insert(&mut p,true);
    let grown:SetReserveResult = set_try_reserve(&mut s,8);
    let mut moved:HashSet<i16> = s;
    let check:SetContains = set_contains(&moved,cast::<i16>(1));
    let peer_remove:SetRemove = set_remove(&mut p,true);
    set_drop(p);
    set_drop(moved);
    return duplicate.status;
}
