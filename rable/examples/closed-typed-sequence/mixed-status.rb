#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==41}
{
 let mut codes:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut codes,1);
 if ready {} else {vec_drop(codes);return 17;}
 let added:bool=vec_try_push(&mut codes,93);
 match vec_try_replace(&mut codes,18446744073709551615,17) {
  Option::<u8>::Some(unexpected)=>{vec_drop(codes);return 99;},
  Option::<u8>::None=>{},
 }
 match vec_try_replace(&mut codes,0,41) {
  Option::<u8>::Some(previous)=>{},
  Option::<u8>::None=>{vec_drop(codes);return 99;},
 }
 match vec_try_pop(&mut codes){
  Option::<u8>::Some(code)=>{vec_drop(codes);return code;},
  Option::<u8>::None=>{vec_drop(codes);return 99;},
 }
}
