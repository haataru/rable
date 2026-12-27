// Public scoped-loan subset: one direct exclusive typed Vec loan to a
// Unit helper, preserving the caller's owner on both allocation outcomes.
#[verified] fn append(v:&mut Vec<i16>) effects [Alloc] ensures{true}
{let room:bool=vec_try_reserve(v,1);if room{let pushed:bool=vec_try_push(v,-321);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==173}
{let mut items:Vec<i16>=vec_empty::<i16>();append(&mut items);let n:u64=vec_len(&items);vec_drop(items);return 173;}
