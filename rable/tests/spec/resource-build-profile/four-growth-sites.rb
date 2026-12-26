#[verified]
fn main()->u8 effects [Alloc]
ensures{result==91}
{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let a:bool=vec_try_reserve(&mut v,1);
 let b:bool=vec_try_reserve(&mut v,2);
 let c:bool=vec_try_reserve(&mut v,3);
 let d:bool=vec_try_reserve(&mut v,4);
 vec_drop(v);
 return 91;
}
