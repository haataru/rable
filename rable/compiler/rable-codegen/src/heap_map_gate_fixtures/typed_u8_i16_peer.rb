#[verified] fn main() -> u8 effects [Alloc]
ensures { result == cast::<u8>(0) || result == cast::<u8>(73) } {
    let mut a: HashMap<u8,i16> = map_empty();
    let mut b: HashMap<bool,u8> = map_empty();
    let ra: MapReserveResult = map_try_reserve(&mut a, 2);
    let rb: MapReserveResult = map_try_reserve(&mut b, 2);
    let p0: MapPutResult<i16> = map_put(&mut a, cast::<u8>(255), cast::<i16>(-32768));
    let p1: MapPutResult<i16> = map_put(&mut a, cast::<u8>(3), cast::<i16>(-1));
    let pb: MapPutResult<u8> = map_put(&mut b, true, cast::<u8>(73));
    let da: MapLookupResult<i16> = map_remove(&mut a, cast::<u8>(255));
    let rp: MapPutResult<i16> = map_put(&mut a, cast::<u8>(3), cast::<i16>(-32767));
    let grown: MapReserveResult = map_try_reserve(&mut a, 4);
    let mut c: HashMap<u8,i16> = a;
    let found: MapLookupResult<i16> = map_get(&c, cast::<u8>(3));
    let peer: MapLookupResult<u8> = map_get(&b, true);
    map_drop(c);
    map_drop(b);
    return peer.value;
}
