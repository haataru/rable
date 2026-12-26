#[verified]
fn main()->u8 effects [Alloc]
ensures{result==21 || result==22 || result==255}
{
 let mut first:Vec<u8>=vec_empty::<u8>();
 let mut second:Vec<u8>=vec_empty::<u8>();
 let first_ready:bool=vec_try_reserve(&mut first,1);
 if first_ready {} else {vec_drop(second);vec_drop(first);return 21;}
 let stored:bool=vec_try_push(&mut first,255);
 if stored {} else {vec_drop(second);vec_drop(first);return 99;}
 let peer_ready:bool=vec_try_reserve(&mut second,1);
 if peer_ready {} else {vec_drop(second);vec_drop(first);return 22;}
 let zero:bool=vec_try_push(&mut second,0);
 if zero {} else {vec_drop(second);vec_drop(first);return 99;}
 let moved:Vec<u8>=first;
 let a:u8=vec_at(&moved,0);
 let b:u8=vec_at(&second,0);
 vec_drop(second);
 vec_drop(moved);
 if a==255 && b==0 {return 255;}
 return 99;
}
