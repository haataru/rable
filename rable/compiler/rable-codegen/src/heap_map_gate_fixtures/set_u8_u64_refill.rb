#[verified] fn main()->bool effects [Alloc] ensures {result==true || result==false} {
    let mut s:HashSet<u8> = set_empty();
    let mut p:HashSet<u64> = set_empty();
    let r:SetReserveResult = set_try_reserve(&mut s,4);
    let peer_capacity:SetReserveResult = set_try_reserve(&mut p,2);
    let first:SetInsertResult = set_insert(&mut s,cast::<u8>(255));
    let peer_insert:SetInsertResult = set_insert(&mut p,cast::<u64>(18446744073709551615));
    let peer_duplicate:SetInsertResult = set_insert(&mut p,cast::<u64>(18446744073709551615));
    let removed:SetRemove = set_remove(&mut s,cast::<u8>(255));
    let absent:SetContains = set_contains(&s,cast::<u8>(255));
    let refill:SetInsertResult = set_insert(&mut s,cast::<u8>(255));
    let grown:SetReserveResult = set_try_reserve(&mut s,8);
    let mut moved:HashSet<u8> = s;
    let check:SetContains = set_contains(&moved,cast::<u8>(255));
    let peer_check:SetContains = set_contains(&p,cast::<u64>(18446744073709551615));
    set_drop(p);
    set_drop(moved);
    return check.present;
}
