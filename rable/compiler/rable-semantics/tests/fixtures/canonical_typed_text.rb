#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}
#[verified] #[total] fn status(n:u64)->u8 ensures{result==42||result==99}
{if n==2{return 42;}else{return 99;}}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20||result==42||result==99}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,2);
 if ready {} else {vec_drop(peer);vec_drop(bytes);return 20;}
 let first:bool=vec_try_push(&mut bytes,195);
 if first {} else {vec_drop(peer);vec_drop(bytes);return 99;}
 let second:bool=vec_try_push(&mut bytes,169);
 if second {} else {vec_drop(peer);vec_drop(bytes);return 99;}
 match string_try_from_utf8(bytes) {
  Result::<String, Vec<u8>>::Ok(text)=>{
   let returned:String=keep(text);
   let n:u64=string_byte_len(&returned);
   let code:u8=status(n);
   let restored:Vec<u8>=string_into_bytes(returned);
   vec_drop(restored);vec_drop(peer);return code;
  },
  Result::<String, Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(peer);return 99;},
 }
}
