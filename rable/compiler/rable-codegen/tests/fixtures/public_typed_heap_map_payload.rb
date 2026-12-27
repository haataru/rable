#[verified] fn main()->u8 effects [Alloc] ensures {result==cast::<u8>(0) || result==cast::<u8>(91)} {
    let mut m:HashMap<i16,u8> = map_empty();
    let r:MapReserveResult = map_try_reserve(&mut m,2);
    let p:MapPutResult<u8> = map_put(&mut m,cast::<i16>(-1),cast::<u8>(91));
    let g:MapReserveResult = map_try_reserve(&mut m,4);
    let mut moved:HashMap<i16,u8> = m;
    let q:MapLookupResult<u8> = map_get(&moved,cast::<i16>(-1));
    map_drop(moved);
    return q.value;
}
