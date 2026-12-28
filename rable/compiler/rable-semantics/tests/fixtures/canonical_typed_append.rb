#[verified] #[total] fn score(n:u64)->u8 ensures{result==22||result==42}
{if n==5{return 42;}else{return 22;}}
#[verified] fn join(a:String,b:String,loan:&Vec<u16>)->u8 effects [Alloc]
ensures{result==22||result==42}
{
 let mut dst:String=a;
 let before:u64=string_byte_len(&dst);
 let marker:u8=score(before);
 let loan_len:u64=vec_len(loan);
 let appended:bool=string_try_append(&mut dst,&b);
 let after:u64=string_byte_len(&dst);
 let code:u8=score(after);
 let left:Vec<u8>=string_into_bytes(dst);
 let right:Vec<u8>=string_into_bytes(b);
 vec_drop(left);vec_drop(right);return code;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20||result==21||result==22||result==42||result==99}
{
 let mut a:Vec<u8>=vec_empty::<u8>();
 let mut b:Vec<u8>=vec_empty::<u8>();
 let peer:Vec<u64>=vec_empty::<u64>();
 let loan:Vec<u16>=vec_empty::<u16>();
 let first:bool=vec_try_reserve(&mut a,2);
 if first{}else{vec_drop(a);vec_drop(b);vec_drop(peer);vec_drop(loan);return 20;}
 let second:bool=vec_try_reserve(&mut b,3);
 if second{}else{vec_drop(a);vec_drop(b);vec_drop(peer);vec_drop(loan);return 21;}
 let a0:bool=vec_try_push(&mut a,194);let a1:bool=vec_try_push(&mut a,128);
 let b0:bool=vec_try_push(&mut b,226);let b1:bool=vec_try_push(&mut b,130);let b2:bool=vec_try_push(&mut b,172);
 match string_try_from_utf8(a) {
  Result::<String,Vec<u8>>::Ok(dst)=>{
   match string_try_from_utf8(b) {
    Result::<String,Vec<u8>>::Ok(src)=>{
     let code:u8=join(dst,src,&loan);
     vec_drop(peer);vec_drop(loan);return code;
    },
    Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);string_drop(dst);vec_drop(peer);vec_drop(loan);return 99;},
   }
  },
  Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(b);vec_drop(peer);vec_drop(loan);return 99;},
 }
}
