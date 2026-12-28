struct Sample<T,const N:u64>{tick:u64,reading:T,tags:[u8;N]}
#[verified] #[total] fn allow(n:u64)->bool ensures{result==true||result==false}
{if n==0{return true;}else{return false;}}
#[verified] fn append(input:Vec<Sample<i16,const 2>>,item:Sample<i16,const 2>)->Vec<Sample<i16,const 2>> effects [Alloc]
ensures{proof_same_owner(result,old(input))}
ensures{(proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_prefix(old(input))) ||
(proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_append(proof_prefix(old(input)),item))}
{
 let mut buffer:Vec<Sample<i16,const 2>>=input;
 let n:u64=vec_len(&buffer);
 let selected:bool=allow(n);
 if selected {let added:bool=vec_try_push(&mut buffer,item);} else {}
 return buffer;
}
#[verified] fn main()->u64 effects [Alloc] ensures{result==0||result==73}
{
 let peer:Vec<u8>=vec_empty::<u8>();
 let mut source:Vec<Sample<i16,const 2>>=vec_empty::<Sample<i16,const 2>>();
 let ok:bool=vec_try_reserve(&mut source,1);
 if ok {} else {vec_drop(source);vec_drop(peer);return 0;}
 let item:Sample<i16,const 2>=new Sample<i16,const 2>{tick:7,reading:-3,tags:[1,255]};
 let returned:Vec<Sample<i16,const 2>>=append(source,item);
 let n:u64=vec_len(&returned);
 let code:u64=score(n);
 vec_drop(returned);vec_drop(peer);return code;
}
#[verified] #[total] fn score(n:u64)->u64 ensures{result==0||result==73}
{if n==1{return n*73;}else{return 0;}}
