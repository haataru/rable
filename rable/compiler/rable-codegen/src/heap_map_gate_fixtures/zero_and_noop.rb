#[verified]
fn main()->u64 effects [Alloc] ensures{result==0}{
    let mut m:HashMap<u64,u64> = map_empty();
    let r0:MapReserveResult=map_try_reserve(&mut m,0);
    let r2:MapReserveResult=map_try_reserve(&mut m,2);
    let noop_or_retry:MapReserveResult=map_try_reserve(&mut m,2);
    let absent:MapLookupResult=map_get(&m,0);
    map_drop(m);
    return absent.value;
}
