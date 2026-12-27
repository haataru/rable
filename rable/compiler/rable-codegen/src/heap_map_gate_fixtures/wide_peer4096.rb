#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==77}{
    let mut left:HashMap<u64,u64> = map_empty();
    let mut right:HashMap<u64,u64> = map_empty();
    let l4096:MapReserveResult=map_try_reserve(&mut left,4096);
    let r4096:MapReserveResult=map_try_reserve(&mut right,4096);
    let l_max:MapPutResult=map_put(&mut left,18446744073709551615,11);
    let l_next:MapPutResult=map_put(&mut left,4095,13);
    let r_max:MapPutResult=map_put(&mut right,18446744073709551615,77);
    let r_next:MapPutResult=map_put(&mut right,4095,79);
    let zero:MapReserveResult=map_try_reserve(&mut left,0);
    let hole:MapLookupResult=map_remove(&mut left,18446744073709551615);
    let retained:MapLookupResult=map_get(&left,4095);
    let mut moved:HashMap<u64,u64> = right;
    let same_value:MapPutResult=map_put(&mut moved,4095,79);
    map_drop(left);
    let capture:MapLookupResult=map_get(&moved,18446744073709551615);
    map_drop(moved);
    return capture.value;
}
