#[verified] fn first(v:&Vec<i16>)->i16 effects [Alloc]
ensures{result==-32768}
{let item:i16=vec_at(v,0);return item;}

#[verified] fn append(v:&mut Vec<i16>, item:i16)->bool effects [Alloc]
ensures{result==true || result==false}
{
 let ready:bool=vec_try_reserve(v,2);
 if ready {let added:bool=vec_try_push(v,item);return added;}
 else {return false;}
}

#[verified] fn main()->u64 effects [Alloc]
ensures{result==0 || result==1 || result==2}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(peer);vec_drop(values);return 0;}
 let added:bool=vec_try_push(&mut values,-32768);
 if added {} else {vec_drop(peer);vec_drop(values);return 99;}
 let row:i16=first(&values);
 let changed:bool=append(&mut values,32767);
 let row_again:i16=first(&values);
 let n:u64=vec_len(&values);
 vec_drop(peer);vec_drop(values);return n;
}
