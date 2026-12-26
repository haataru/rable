#[verified]
fn fresh_buffer()->Vec<u8> effects [Alloc]
ensures{proof_fresh_owner(result)}
ensures{proof_len(result)==0 && proof_cap(result)==0}
{
 let v:Vec<u8>=vec_empty::<u8>();
 return v;
}
#[verified]
fn sample(v:&Vec<u8>)->u8 effects [Alloc]
requires{proof_len(v)>0}
ensures{result==proof_at(v,0)}
{ return vec_at(v,0); }
#[verified]
fn main()->u8 effects [Alloc]
ensures{result==17 || result==173}
{
 let mut v:Vec<u8>=fresh_buffer();
 let ready:bool=vec_try_reserve(&mut v,1);
 if ready {} else {vec_drop(v);return 17;}
 let added:bool=vec_try_push(&mut v,173);
 if added {} else {vec_drop(v);return 99;}
 let value:u8=sample(&v);
 vec_drop(v);
 return value;
}
