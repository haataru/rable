#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==81}{
    let mut m:HashMap<u64,u64> = map_empty();
    let mut peer:HashMap<u64,u64> = map_empty();
    let r4:MapReserveResult=map_try_reserve(&mut m,4);
    let maximal:MapPutResult=map_put(&mut m,18446744073709551615,255);
    let a:MapPutResult=map_put(&mut m,7,17);
    let b:MapPutResult=map_put(&mut m,15,31);
    let c:MapPutResult=map_put(&mut m,23,41);
    let rp:MapReserveResult=map_try_reserve(&mut peer,2);
    let p:MapPutResult=map_put(&mut peer,18446744073709551615,13);
    let hole:MapLookupResult=map_remove(&mut m,18446744073709551615);
    let replace_past_hole:MapPutResult=map_put(&mut m,23,73);
    let zero:MapPutResult=map_put(&mut m,0,5);
    let r8:MapReserveResult=map_try_reserve(&mut m,8);
    let d:MapPutResult=map_put(&mut m,31,51);
    let e:MapPutResult=map_put(&mut m,39,61);
    let f:MapPutResult=map_put(&mut m,47,71);
    let g:MapPutResult=map_put(&mut m,55,81);
    let full:MapPutResult=map_put(&mut m,63,91);
    let second_hole:MapLookupResult=map_remove(&mut m,31);
    let captured:MapPutResult=map_put(&mut m,55,99);
    let still_peer:MapLookupResult=map_get(&peer,18446744073709551615);
    map_drop(peer);
    let still_zero:MapLookupResult=map_get(&m,0);
    map_drop(m);
    return captured.value;
}
