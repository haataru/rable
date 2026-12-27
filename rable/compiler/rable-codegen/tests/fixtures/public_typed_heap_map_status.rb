#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(0) || result==cast::<u64>(1)} {
    let mut m:HashMap<bool,i16> = map_empty();
    let r:MapReserveResult = map_try_reserve(&mut m,2);
    let p:MapPutResult<i16> = map_put(&mut m,false,cast::<i16>(-32768));
    let q:MapPutResult<i16> = map_put(&mut m,false,cast::<i16>(-7));
    let g:MapLookupResult<i16> = map_get(&m,false);
    map_drop(m);
    return g.status;
}
