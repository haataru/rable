
#[verified] fn main()->u8 effects [Alloc] ensures{result==157}
{
 let mut values:Vec<i32>=vec_empty::<i32>();
 let ready:bool=vec_try_reserve(&mut values,0);
 if ready {} else {vec_drop(values);return 99;}
 let count:u64=vec_len(&values);
 vec_drop(values);
 return 157;
}
