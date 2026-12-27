#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==22 || result==44} {
 let mut a:Vec<u8>=vec_empty::<u8>();
 let mut b:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let first:bool=vec_try_reserve(&mut a,64);
 if first{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 20;}
 let second:bool=vec_try_reserve(&mut b,1);
 if second{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 21;}
 let third:bool=vec_try_reserve(&mut peer,1);
 if third{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 22;}
 let independent:bool=vec_try_push(&mut peer,4660);
 let a0:bool=vec_try_push(&mut a,97);
 let a1:bool=vec_try_push(&mut a,97);
 let a2:bool=vec_try_push(&mut a,97);
 let a3:bool=vec_try_push(&mut a,97);
 let a4:bool=vec_try_push(&mut a,97);
 let a5:bool=vec_try_push(&mut a,97);
 let a6:bool=vec_try_push(&mut a,97);
 let a7:bool=vec_try_push(&mut a,97);
 let a8:bool=vec_try_push(&mut a,97);
 let a9:bool=vec_try_push(&mut a,97);
 let a10:bool=vec_try_push(&mut a,97);
 let a11:bool=vec_try_push(&mut a,97);
 let a12:bool=vec_try_push(&mut a,97);
 let a13:bool=vec_try_push(&mut a,97);
 let a14:bool=vec_try_push(&mut a,97);
 let a15:bool=vec_try_push(&mut a,97);
 let a16:bool=vec_try_push(&mut a,97);
 let a17:bool=vec_try_push(&mut a,97);
 let a18:bool=vec_try_push(&mut a,97);
 let a19:bool=vec_try_push(&mut a,97);
 let a20:bool=vec_try_push(&mut a,97);
 let a21:bool=vec_try_push(&mut a,97);
 let a22:bool=vec_try_push(&mut a,97);
 let a23:bool=vec_try_push(&mut a,97);
 let a24:bool=vec_try_push(&mut a,97);
 let a25:bool=vec_try_push(&mut a,97);
 let a26:bool=vec_try_push(&mut a,97);
 let a27:bool=vec_try_push(&mut a,97);
 let a28:bool=vec_try_push(&mut a,97);
 let a29:bool=vec_try_push(&mut a,97);
 let a30:bool=vec_try_push(&mut a,97);
 let a31:bool=vec_try_push(&mut a,97);
 let a32:bool=vec_try_push(&mut a,97);
 let a33:bool=vec_try_push(&mut a,97);
 let a34:bool=vec_try_push(&mut a,97);
 let a35:bool=vec_try_push(&mut a,97);
 let a36:bool=vec_try_push(&mut a,97);
 let a37:bool=vec_try_push(&mut a,97);
 let a38:bool=vec_try_push(&mut a,97);
 let a39:bool=vec_try_push(&mut a,97);
 let a40:bool=vec_try_push(&mut a,97);
 let a41:bool=vec_try_push(&mut a,97);
 let a42:bool=vec_try_push(&mut a,97);
 let a43:bool=vec_try_push(&mut a,97);
 let a44:bool=vec_try_push(&mut a,97);
 let a45:bool=vec_try_push(&mut a,97);
 let a46:bool=vec_try_push(&mut a,97);
 let a47:bool=vec_try_push(&mut a,97);
 let a48:bool=vec_try_push(&mut a,97);
 let a49:bool=vec_try_push(&mut a,97);
 let a50:bool=vec_try_push(&mut a,97);
 let a51:bool=vec_try_push(&mut a,97);
 let a52:bool=vec_try_push(&mut a,97);
 let a53:bool=vec_try_push(&mut a,97);
 let a54:bool=vec_try_push(&mut a,97);
 let a55:bool=vec_try_push(&mut a,97);
 let a56:bool=vec_try_push(&mut a,97);
 let a57:bool=vec_try_push(&mut a,97);
 let a58:bool=vec_try_push(&mut a,97);
 let a59:bool=vec_try_push(&mut a,97);
 let a60:bool=vec_try_push(&mut a,97);
 let a61:bool=vec_try_push(&mut a,97);
 let a62:bool=vec_try_push(&mut a,97);
 let a63:bool=vec_try_push(&mut a,97);
 let b0:bool=vec_try_push(&mut b,98);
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
