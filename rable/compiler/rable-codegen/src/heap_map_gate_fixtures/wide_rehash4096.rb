#[verified]
fn main()->u64 effects [Alloc] ensures{result==1 || result==2}{
    let mut m:HashMap<u64,u64> = map_empty();
    let reserved:MapReserveResult=map_try_reserve(&mut m,2048);
    let insert_0:MapPutResult=map_put(&mut m,4095,1);
    let insert_1:MapPutResult=map_put(&mut m,8191,2);
    let insert_2:MapPutResult=map_put(&mut m,12287,3);
    let insert_3:MapPutResult=map_put(&mut m,16383,4);
    let insert_4:MapPutResult=map_put(&mut m,20479,5);
    let insert_5:MapPutResult=map_put(&mut m,24575,6);
    let insert_6:MapPutResult=map_put(&mut m,28671,7);
    let insert_7:MapPutResult=map_put(&mut m,32767,8);
    let insert_8:MapPutResult=map_put(&mut m,36863,9);
    let insert_9:MapPutResult=map_put(&mut m,40959,10);
    let insert_10:MapPutResult=map_put(&mut m,45055,11);
    let insert_11:MapPutResult=map_put(&mut m,49151,12);
    let growth:MapReserveResult=map_try_reserve(&mut m,4096);
    map_drop(m);
    return growth.status;
}
