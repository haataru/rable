#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==22 || result==42} {
 let mut a:Vec<u8>=vec_empty::<u8>();
 let mut b:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let first:bool=vec_try_reserve(&mut a,8);
 if first{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 20;}
 let second:bool=vec_try_reserve(&mut b,3);
 if second{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 21;}
 let third:bool=vec_try_reserve(&mut peer,1);
 if third{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 22;}
 let independent:bool=vec_try_push(&mut peer,4660);
 let a0:bool=vec_try_push(&mut a,194);let a1:bool=vec_try_push(&mut a,128);
 let b0:bool=vec_try_push(&mut b,226);let b1:bool=vec_try_push(&mut b,130);let b2:bool=vec_try_push(&mut b,172);
 match string_try_from_utf8(a) {
 Result::<String,Vec<u8>>::Ok(t)=>{
   let mut dst:String=t;
   match string_try_from_utf8(b) {
   Result::<String,Vec<u8>>::Ok(src)=>{
     let appended:bool=string_try_append(&mut dst,&src);
     if appended {let n:u64=string_byte_len(&dst);let last:u8=string_byte_at(&dst,0);let source_first:u8=string_byte_at(&src,0);let preserved:u16=vec_at(&peer,0);string_drop(dst);string_drop(src);vec_drop(peer);return 42;}
     else {let n:u64=string_byte_len(&dst);let last:u8=string_byte_at(&dst,0);let source_first:u8=string_byte_at(&src,0);let preserved:u16=vec_at(&peer,0);string_drop(dst);string_drop(src);vec_drop(peer);return 44;}
   },
   Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);string_drop(dst);vec_drop(peer);return 99;},
   }
 },
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(b);vec_drop(peer);return 99;},
 }
}
