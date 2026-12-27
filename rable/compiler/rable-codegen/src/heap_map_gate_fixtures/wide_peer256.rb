#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==77}{
    let mut left:HashMap<u64,u64> = map_empty();
    let mut right:HashMap<u64,u64> = map_empty();
    let l64:MapReserveResult=map_try_reserve(&mut left,64);
    let r256:MapReserveResult=map_try_reserve(&mut right,256);
    let maximal:MapPutResult=map_put(&mut left,18446744073709551615,50);
    let l_first:MapPutResult=map_put(&mut left,63,51);
    let l_second:MapPutResult=map_put(&mut left,319,53);
    let r_first:MapPutResult=map_put(&mut right,255,77);
    let r_second:MapPutResult=map_put(&mut right,511,79);
    let r_zero:MapPutResult=map_put(&mut right,0,0);
    let hole:MapLookupResult=map_remove(&mut left,18446744073709551615);
    let same_left:MapPutResult=map_put(&mut left,63,51);
    let l256:MapReserveResult=map_try_reserve(&mut left,256);
    let check_left:MapLookupResult=map_get(&left,319);
    let still_right:MapLookupResult=map_get(&right,511);
    let mut moved:HashMap<u64,u64> = right;
    let same_peer:MapPutResult=map_put(&mut moved,255,77);
    map_drop(left);
    let captured:MapLookupResult=map_get(&moved,255);
    let still_zero:MapLookupResult=map_get(&moved,0);
    map_drop(moved);
    return captured.value;
}
