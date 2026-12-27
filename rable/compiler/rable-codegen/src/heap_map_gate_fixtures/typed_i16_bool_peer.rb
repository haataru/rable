#[verified] fn main() -> u64 effects [Alloc]
ensures { result == cast::<u64>(0) || result == cast::<u64>(1) } {
    let mut a: HashMap<i16,bool> = map_empty();
    let mut b: HashMap<u64,u8> = map_empty();
    let ra: MapReserveResult = map_try_reserve(&mut a, 2);
    let rb: MapReserveResult = map_try_reserve(&mut b, 2);
    let p0: MapPutResult<bool> = map_put(&mut a, cast::<i16>(-1), true);
    let p1: MapPutResult<bool> = map_put(&mut a, cast::<i16>(1), false);
    let pb: MapPutResult<u8> = map_put(&mut b, cast::<u64>(18446744073709551615), cast::<u8>(41));
    let da: MapLookupResult<bool> = map_remove(&mut a, cast::<i16>(-1));
    let rp: MapPutResult<bool> = map_put(&mut a, cast::<i16>(1), true);
    let grown: MapReserveResult = map_try_reserve(&mut a, 4);
    let mut c: HashMap<i16,bool> = a;
    let found: MapLookupResult<bool> = map_get(&c, cast::<i16>(1));
    let peer: MapLookupResult<u8> = map_get(&b, cast::<u64>(18446744073709551615));
    map_drop(c);
    map_drop(b);
    return found.status;
}
