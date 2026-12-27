#[verified] fn main()->u8 effects [Alloc]
ensures{result==17 || result==93}
{
 let mut codes:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut codes,1);
 if ready {} else {vec_drop(codes);return 17;}
 let added:bool=vec_try_push(&mut codes,93);
 match vec_try_pop(&mut codes){
  Option::<u8>::Some(code)=>{vec_drop(codes);return code;},
  Option::<u8>::None=>{vec_drop(codes);return 99;},
 }
}
