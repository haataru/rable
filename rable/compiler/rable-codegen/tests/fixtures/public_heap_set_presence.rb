#[verified] fn main()->bool effects [Alloc] ensures {result==true || result==false} {
    let mut flags:HashSet<bool> = set_empty();
    let reserve:SetReserveResult = set_try_reserve(&mut flags,2);
    let inserted:SetInsertResult = set_insert(&mut flags,false);
    let removed:SetRemove = set_remove(&mut flags,false);
    let absent:SetContains = set_contains(&flags,false);
    let mut moved:HashSet<bool> = flags;
    set_drop(moved);
    return removed.removed;
}
