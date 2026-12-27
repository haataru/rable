#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==11}{
    let mut ledger:HashMap<u64,u64> = map_empty();
    let r1:MapReserveResult=map_try_reserve(&mut ledger,2);
    let r2:MapReserveResult=map_try_reserve(&mut ledger,2);
    let zero:MapPutResult=map_put(&mut ledger,0,11);
    let collision:MapPutResult=map_put(&mut ledger,2,67);
    let previous:MapPutResult=map_put(&mut ledger,0,99);
    map_drop(ledger);
    return previous.value;
}
