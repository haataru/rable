struct Sample {reading:i16,valid:bool,code:u8}
#[verified] fn main()->u8 effects [Alloc]
ensures{result==17 || result==137}
{
 let mut rows:Vec<Sample>=vec_empty::<Sample>();
 let ready:bool=vec_try_reserve(&mut rows,1);
 if ready {} else {vec_drop(rows);return 17;}
 let first:Sample=new Sample{reading:-32768,valid:true,code:137};
 let next:Sample=new Sample{reading:32767,valid:false,code:41};
 let added:bool=vec_try_push(&mut rows,first);
 match vec_try_replace(&mut rows,0,next){
  Option::<Sample>::Some(previous)=>{let code:u8=previous.code;vec_drop(rows);return code;},
  Option::<Sample>::None=>{vec_drop(rows);return 99;},
 }
}
