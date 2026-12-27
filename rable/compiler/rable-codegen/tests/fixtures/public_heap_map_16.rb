#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==61}{
    let mut m:HashMap<u64,u64> = map_empty();
    let r:MapReserveResult=map_try_reserve(&mut m,16);
    let p:MapPutResult=map_put(&mut m,15,37);
    let q:MapPutResult=map_put(&mut m,31,61);
    let deleted:MapLookupResult=map_remove(&mut m,15);
    let small:MapReserveResult=map_try_reserve(&mut m,0);
    let mut moved:HashMap<u64,u64> = m;
    let retained:MapLookupResult=map_get(&moved,31);
    map_drop(moved);
    return retained.value;
}
