struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn inspect(v:&Vec<Reading>, other:&mut Vec<Limit>)->u8 effects [Alloc] ensures{result==42||result==99}
{
 let n:u64=vec_len(v);
 let code:u8=status(n);
 let ready:bool=vec_try_reserve(other,1);
 return code;
}
#[verified] #[total] fn status(n:u64)->u8 ensures{result==42||result==99}
{if n==0{return 42;}else{return 99;}}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42||result==99}
{
 let readings:Vec<Reading>=vec_empty::<Reading>();
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let answer:u8=inspect(&readings,&mut limits);
 vec_drop(readings);vec_drop(limits);
 return answer;
}
