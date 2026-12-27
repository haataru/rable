#[verified] fn main()->bool effects [Alloc] ensures { result==true || result==false } {
    let mut m:HashMap<u8,i16> = map_empty();
    let mut peer:HashMap<bool,u64> = map_empty();
    let grow:MapReserveResult = map_try_reserve(&mut m,2);
    let a:MapPutResult<i16> = map_put(&mut m,cast::<u8>(1),cast::<i16>(-32768));
    let mut it:MapCursor<u8,i16> = map_iter_begin(&m);
    let peer_grow:MapReserveResult = map_try_reserve(&mut peer,2);
    let b:MapPutResult<u64> = map_put(&mut peer,true,cast::<u64>(18446744073709551615));
    let peer_grow2:MapReserveResult = map_try_reserve(&mut peer,4);
    let peer_value:MapLookupResult<u64> = map_get(&peer,true);
    let next:MapIterResult<u8,i16> = map_iter_next(&mut it);
    let eof:MapIterResult<u8,i16> = map_iter_next(&mut it);
    map_iter_end(it);
    map_drop(peer);
    map_drop(m);
    return next.present;
}
