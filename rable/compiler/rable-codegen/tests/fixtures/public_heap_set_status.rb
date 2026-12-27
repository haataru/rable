#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(1) || result==cast::<u64>(2)} {
    let mut ids:HashSet<u8> = set_empty();
    let first:SetReserveResult = set_try_reserve(&mut ids,4);
    let inserted:SetInsertResult = set_insert(&mut ids,cast::<u8>(255));
    let duplicate:SetInsertResult = set_insert(&mut ids,cast::<u8>(255));
    let retry:SetReserveResult = set_try_reserve(&mut ids,2);
    let check:SetContains = set_contains(&ids,cast::<u8>(255));
    set_drop(ids);
    return duplicate.status;
}
