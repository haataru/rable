
#[verified] fn main()->u8 effects [Alloc]
ensures{result==13 || result==29 || result==73}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(values);return 13;}
 let added:bool=vec_try_push(&mut values,-12345);
 if added {} else {vec_drop(values);return 99;}
 let grown:bool=vec_try_reserve(&mut values,2);
 if grown {
   let added_next:bool=vec_try_push(&mut values,32767);
   if added_next {} else {vec_drop(values);return 99;}
   let moved:Vec<i16>=values;
   let first:i16=vec_at(&moved,0);
   let second:i16=vec_at(&moved,1);
   let count:u64=vec_len(&moved);
   vec_drop(moved);return 73;
 } else {
   let retained:i16=vec_at(&values,0);
   vec_drop(values);return 29;
 }
}
