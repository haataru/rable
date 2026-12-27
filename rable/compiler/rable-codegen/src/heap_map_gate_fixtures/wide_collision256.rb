#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==105}{
    let mut m:HashMap<u64,u64> = map_empty();
    let first:MapReserveResult=map_try_reserve(&mut m,128);
    let retry:MapReserveResult=map_try_reserve(&mut m,128);
    let maximal:MapPutResult=map_put(&mut m,18446744073709551615,101);
    let a:MapPutResult=map_put(&mut m,127,102);
    let b:MapPutResult=map_put(&mut m,255,103);
    let c:MapPutResult=map_put(&mut m,383,104);
    let d:MapPutResult=map_put(&mut m,511,105);
    let e:MapPutResult=map_put(&mut m,639,106);
    let hole:MapLookupResult=map_remove(&mut m,18446744073709551615);
    let past_hole:MapLookupResult=map_get(&m,511);
    let same_value:MapPutResult=map_put(&mut m,511,105);
    let refill:MapPutResult=map_put(&mut m,767,107);
    let grow:MapReserveResult=map_try_reserve(&mut m,256);
    let retained:MapLookupResult=map_get(&m,511);
    let wrap:MapPutResult=map_put(&mut m,18446744073709551615,108);
    let wrapped:MapLookupResult=map_get(&m,18446744073709551615);
    let absent:MapLookupResult=map_get(&m,895);
    map_drop(m);
    return retained.value;
}
