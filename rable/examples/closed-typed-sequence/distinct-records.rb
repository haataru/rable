
struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn main()->u8 effects [Alloc]
ensures{result==31 || result==37 || result==149}
{
 let mut readings:Vec<Reading>=vec_empty::<Reading>();
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let ready:bool=vec_try_reserve(&mut readings,1);
 if ready {} else {vec_drop(limits);vec_drop(readings);return 31;}
 let item:Reading=new Reading{code:149,present:true,value:-32768};
 let stored:bool=vec_try_push(&mut readings,item);
 if stored {} else {vec_drop(limits);vec_drop(readings);return 99;}
 let peer_ready:bool=vec_try_reserve(&mut limits,1);
 if peer_ready {} else {vec_drop(limits);vec_drop(readings);return 37;}
 let limit:Limit=new Limit{code:0,present:false,value:32767};
 let peer_stored:bool=vec_try_push(&mut limits,limit);
 if peer_stored {} else {vec_drop(limits);vec_drop(readings);return 99;}
 let saved:Reading=vec_at(&readings,0);
 let bound:Limit=vec_at(&limits,0);
 if saved.present {} else {vec_drop(limits);vec_drop(readings);return 99;}
 if bound.present {vec_drop(limits);vec_drop(readings);return 99;} else {}
 vec_drop(limits);vec_drop(readings);
 return saved.code;
}
