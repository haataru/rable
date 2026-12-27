#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==93}{
    let mut m:HashMap<u64,u64> = map_empty();
    let empty:MapLookupResult=map_get(&m,0);
    let full_zero:MapPutResult=map_put(&mut m,0,9);
    let r2:MapReserveResult=map_try_reserve(&mut m,2);
    let one:MapPutResult=map_put(&mut m,1,18446744073709551615);
    let collision:MapPutResult=map_put(&mut m,3,93);
    let full:MapPutResult=map_put(&mut m,5,77);
    let replace:MapPutResult=map_put(&mut m,1,42);
    let delete_head:MapLookupResult=map_remove(&mut m,1);
    let after_hole:MapLookupResult=map_get(&m,3);
    let absent_remove:MapLookupResult=map_remove(&mut m,1);
    let r4:MapReserveResult=map_try_reserve(&mut m,4);
    let maximal:MapPutResult=map_put(&mut m,18446744073709551615,0);
    let wrap:MapPutResult=map_put(&mut m,7,41);
    let r8:MapReserveResult=map_try_reserve(&mut m,8);
    let mut moved:HashMap<u64,u64> = m;
    let captured:MapLookupResult=map_get(&moved,3);
    let remove_zero:MapLookupResult=map_remove(&mut moved,18446744073709551615);
    let absent_after:MapLookupResult=map_get(&moved,18446744073709551615);
    map_drop(moved);
    return captured.value;
}
