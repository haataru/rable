
#[verified] fn main()->u8 effects [Alloc] ensures{result==91}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut values,33);
 vec_drop(values);return 91;
}
