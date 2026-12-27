// Fixed public Text build smoke: one reserve decision, strict UTF-8 conversion.
// No String append or arbitrary input in this closed profile.
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43} {
 let mut v:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut v,2);if ready{}else{vec_drop(v);return 20;}
 let p0:bool=vec_try_push(&mut v,194);
 let p1:bool=vec_try_push(&mut v,128);
 match string_try_from_utf8(v) {
 Result::<String,Vec<u8>>::Ok(t)=>{let n:u64=string_byte_len(&t);string_drop(t);return 42;},
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);return 43;},
 }
}
