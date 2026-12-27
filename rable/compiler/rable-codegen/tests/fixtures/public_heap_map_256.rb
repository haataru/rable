#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==113}{
    let mut measurements:HashMap<u64,u64> = map_empty();
    let initial:MapReserveResult=map_try_reserve(&mut measurements,128);
    let first:MapPutResult=map_put(&mut measurements,127,81);
    let collided:MapPutResult=map_put(&mut measurements,255,113);
    let updated:MapPutResult=map_put(&mut measurements,127,97);
    let removed:MapLookupResult=map_remove(&mut measurements,127);
    let reserve:MapReserveResult=map_try_reserve(&mut measurements,256);
    let absent:MapLookupResult=map_get(&measurements,127);
    let mut result_map:HashMap<u64,u64> = measurements;
    let kept:MapLookupResult=map_get(&result_map,255);
    map_drop(result_map);
    return kept.value;
}
