#[verified] fn main()->u8 effects [Alloc] ensures { result==cast::<u8>(0) || result==cast::<u8>(73) } {
    let mut m:HashMap<i16,u8> = map_empty();
    let grow:MapReserveResult = map_try_reserve(&mut m,4);
    let a:MapPutResult<u8> = map_put(&mut m,cast::<i16>(-1),cast::<u8>(42));
    let b:MapPutResult<u8> = map_put(&mut m,cast::<i16>(3),cast::<u8>(59));
    let c:MapPutResult<u8> = map_put(&mut m,cast::<i16>(7),cast::<u8>(73));
    let stale:MapLookupResult<u8> = map_remove(&mut m,cast::<i16>(3));
    let mut it:MapCursor<i16,u8> = map_iter_begin(&m);
    let first:MapIterResult<i16,u8> = map_iter_next(&mut it);
    let second:MapIterResult<i16,u8> = map_iter_next(&mut it);
    let eof:MapIterResult<i16,u8> = map_iter_next(&mut it);
    let eof2:MapIterResult<i16,u8> = map_iter_next(&mut it);
    map_iter_end(it);
    let restored:MapLookupResult<u8> = map_get(&m,cast::<i16>(7));
    let mut it2:MapCursor<i16,u8> = map_iter_begin(&m);
    let again:MapIterResult<i16,u8> = map_iter_next(&mut it2);
    map_iter_end(it2);
    map_drop(m);
    return again.value;
}
