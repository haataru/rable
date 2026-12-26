
#[verified] fn main()->u8 effects [Alloc] ensures{result==91}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let first:bool=vec_try_reserve(&mut values,1);
 let second:bool=vec_try_reserve(&mut values,2);
 let third:bool=vec_try_reserve(&mut values,3);
 let fourth:bool=vec_try_reserve(&mut values,4);
 vec_drop(values);return 91;
}
