// Proof-only scoped UTF-8 owner round-trip. Repair the actual rejected raw
// owner, transfer a valid String to a helper, then explicitly recover bytes.
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}

#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut bytes,3);
 if ready {} else {vec_drop(bytes);return 20;}
 let a:bool=vec_try_push(&mut bytes,226);let b:bool=vec_try_push(&mut bytes,130);
 match string_try_from_utf8(bytes) {
  Result::<String, Vec<u8>>::Ok(text)=>{string_drop(text);return 99;},
  Result::<String, Vec<u8>>::Err(raw)=>{
   let first:u8=vec_at(&raw,0);let second:u8=vec_at(&raw,1);
   let mut repaired:Vec<u8>=raw;let pushed:bool=vec_try_push(&mut repaired,172);
   match string_try_from_utf8(repaired) {
    Result::<String, Vec<u8>>::Ok(text)=>{
     let returned:String=keep(text);
     let n:u64=string_byte_len(&returned);let last:u8=string_byte_at(&returned,2);
     let restored:Vec<u8>=string_into_bytes(returned);
     vec_drop(restored);return 42;
    },
    Result::<String, Vec<u8>>::Err(raw_again)=>{vec_drop(raw_again);return 99;},
   }
  },
 }
}
