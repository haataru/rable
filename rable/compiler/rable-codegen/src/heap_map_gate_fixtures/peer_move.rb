#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==41}{
    let mut left:HashMap<u64,u64> = map_empty();
    let mut right:HashMap<u64,u64> = map_empty();
    let l2:MapReserveResult=map_try_reserve(&mut left,2);
    let r2:MapReserveResult=map_try_reserve(&mut right,2);
    let l_insert:MapPutResult=map_put(&mut left,0,0);
    let r_insert:MapPutResult=map_put(&mut right,0,41);
    let r_max:MapPutResult=map_put(&mut right,18446744073709551615,18446744073709551615);
    let r_same:MapPutResult=map_put(&mut right,0,41);
    let l4:MapReserveResult=map_try_reserve(&mut left,4);
    let l_collision:MapPutResult=map_put(&mut left,4,93);
    let l_remove:MapLookupResult=map_remove(&mut left,0);
    let mut moved:HashMap<u64,u64> = right;
    let r_lookup:MapLookupResult=map_get(&moved,0);
    map_drop(left);
    let r_after_drop:MapLookupResult=map_get(&moved,18446744073709551615);
    map_drop(moved);
    return r_lookup.value;
}
