#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==107}{
    let mut table:HashMap<u64,u64> = map_empty();
    let mut peer:HashMap<u64,u64> = map_empty();
    let primary:MapReserveResult=map_try_reserve(&mut table,32);
    let first:MapPutResult=map_put(&mut table,31,107);
    let collide:MapPutResult=map_put(&mut table,95,19);
    let secondary:MapReserveResult=map_try_reserve(&mut peer,16);
    let peer_entry:MapPutResult=map_put(&mut peer,31,73);
    let grown:MapReserveResult=map_try_reserve(&mut table,64);
    let removed:MapLookupResult=map_remove(&mut table,95);
    let kept:MapLookupResult=map_get(&table,31);
    let mut transferred:HashMap<u64,u64> = peer;
    map_drop(table);
    let peer_kept:MapLookupResult=map_get(&transferred,31);
    map_drop(transferred);
    return kept.value;
}
