#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==211}{
    let mut m:HashMap<u64,u64> = map_empty();
    let first:MapReserveResult=map_try_reserve(&mut m,16);
    let second:MapReserveResult=map_try_reserve(&mut m,16);
    let maximal:MapPutResult=map_put(&mut m,18446744073709551615,101);
    let insert_0:MapPutResult=map_put(&mut m,15,102);
    let insert_1:MapPutResult=map_put(&mut m,31,103);
    let insert_2:MapPutResult=map_put(&mut m,47,104);
    let insert_3:MapPutResult=map_put(&mut m,63,105);
    let insert_4:MapPutResult=map_put(&mut m,79,106);
    let insert_5:MapPutResult=map_put(&mut m,95,107);
    let insert_6:MapPutResult=map_put(&mut m,111,108);
    let insert_7:MapPutResult=map_put(&mut m,127,109);
    let insert_8:MapPutResult=map_put(&mut m,143,110);
    let insert_9:MapPutResult=map_put(&mut m,159,111);
    let insert_10:MapPutResult=map_put(&mut m,175,112);
    let insert_11:MapPutResult=map_put(&mut m,191,113);
    let insert_12:MapPutResult=map_put(&mut m,207,114);
    let insert_13:MapPutResult=map_put(&mut m,223,115);
    let insert_14:MapPutResult=map_put(&mut m,239,116);
    let full:MapPutResult=map_put(&mut m,255,201);
    let hole:MapLookupResult=map_remove(&mut m,18446744073709551615);
    let past_hole:MapLookupResult=map_get(&m,239);
    let capture:MapPutResult=map_put(&mut m,239,116);
    let refill:MapPutResult=map_put(&mut m,255,201);
    let grow:MapReserveResult=map_try_reserve(&mut m,64);
    let old_value:MapLookupResult=map_get(&m,239);
    let fresh:MapPutResult=map_put(&mut m,511,211);
    let fresh_lookup:MapLookupResult=map_get(&m,511);
    map_drop(m);
    return fresh_lookup.value;
}
