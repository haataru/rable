#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==77}{
    let mut left:HashMap<u64,u64> = map_empty();
    let mut right:HashMap<u64,u64> = map_empty();
    let l16:MapReserveResult=map_try_reserve(&mut left,16);
    let r64:MapReserveResult=map_try_reserve(&mut right,64);
    let l_first:MapPutResult=map_put(&mut left,63,51);
    let l_second:MapPutResult=map_put(&mut left,127,53);
    let r_first:MapPutResult=map_put(&mut right,63,77);
    let r_second:MapPutResult=map_put(&mut right,127,79);
    let r_zero:MapPutResult=map_put(&mut right,0,0);
    let l64:MapReserveResult=map_try_reserve(&mut left,64);
    let check_left:MapLookupResult=map_get(&left,127);
    let still_right:MapLookupResult=map_get(&right,127);
    let mut moved:HashMap<u64,u64> = right;
    let same_value:MapPutResult=map_put(&mut moved,63,77);
    map_drop(left);
    let captured:MapLookupResult=map_get(&moved,63);
    let still_zero:MapLookupResult=map_get(&moved,0);
    map_drop(moved);
    return captured.value;
}
