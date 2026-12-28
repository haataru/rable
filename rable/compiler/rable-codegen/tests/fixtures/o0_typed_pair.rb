#[verified] fn inspect(first:&Vec<i16>,second:&mut Vec<i16>) effects [Alloc] ensures{true}
{
 let value:i16=vec_at(first,0);
 let room:bool=vec_try_reserve(second,1);
 if room {let added:bool=vec_try_push(second,-123);} else {}
 return;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut first:Vec<i16>=vec_empty::<i16>();
 let mut second:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let enough:bool=vec_try_reserve(&mut first,1);
 if enough {} else {vec_drop(first);vec_drop(second);vec_drop(peer);return 17;}
 let added:bool=vec_try_push(&mut first,321);
 if added {} else {vec_drop(first);vec_drop(second);vec_drop(peer);return 99;}
 inspect(&first,&mut second);
 let count:u64=vec_len(&second);
 vec_drop(first);vec_drop(second);vec_drop(peer);return 42;
}
