#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==89}{
    let mut table:HashMap<u64,u64> = map_empty();
    let first:MapReserveResult=map_try_reserve(&mut table,512);
    let a:MapPutResult=map_put(&mut table,511,119);
    let b:MapPutResult=map_put(&mut table,4607,57);
    let removed:MapLookupResult=map_remove(&mut table,511);
    let replaced:MapPutResult=map_put(&mut table,4607,89);
    let grown:MapReserveResult=map_try_reserve(&mut table,4096);
    let captured:MapLookupResult=map_get(&table,4607);
    map_drop(table);
    return captured.value;
}
