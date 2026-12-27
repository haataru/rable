#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==37}{
    let mut readings:HashMap<u64,u64> = map_empty();
    let r:MapReserveResult=map_try_reserve(&mut readings,4);
    let first:MapPutResult=map_put(&mut readings,4,73);
    let second:MapPutResult=map_put(&mut readings,8,37);
    let removed:MapLookupResult=map_remove(&mut readings,4);
    let mut moved:HashMap<u64,u64> = readings;
    let retained:MapLookupResult=map_get(&moved,8);
    map_drop(moved);
    return retained.value;
}
