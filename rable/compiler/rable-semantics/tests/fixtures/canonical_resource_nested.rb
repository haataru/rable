#[verified] #[total] fn score(n:u64)->u64 ensures {result==0||result==73}
{if n==1{return n*73;}else{return 0;}}

#[verified] fn enrich(v:Vec<u8>)->Vec<u8> effects [Alloc]
ensures {proof_same_owner(result,old(v))}
ensures {proof_len(result)==proof_len(old(v)) && proof_cap(result)>=proof_cap(old(v))}
ensures {forall i:u64 in 0..proof_len(old(v)) {proof_at(result,i)==proof_at(old(v),i)}}
{
    let mut w:Vec<u8> = v;
    let length:u64=vec_len(&w);
    let code:u64=score(length);
    if code==73 {
        let target:u64=2;
        let ok:bool=vec_try_reserve(&mut w,target);
        let denied:bool=invert(ok);
        if denied {} else {}
    } else {}
    return w;
}

#[verified] #[total] fn invert(flag:bool)->bool ensures {result==!flag}
{return !flag;}

#[verified] fn inspect(v:&Vec<u8>)->u64 effects [Alloc] ensures {result==proof_len(v)}
{return vec_len(v);}

#[verified] fn main()->u64 effects [Alloc] ensures {result==0||result==73}
{
    let mut v:Vec<u8> = vec_empty::<u8>();
    let mut peer:Vec<u8> = vec_empty::<u8>();
    let ok:bool=vec_try_reserve(&mut v,1);
    if ok {} else {vec_drop(peer);vec_drop(v);return 0;}
    let ok_peer:bool=vec_try_reserve(&mut peer,1);
    if ok_peer {} else {vec_drop(peer);vec_drop(v);return 0;}
    let pushed:bool=vec_try_push(&mut v,42);
    if pushed {} else {vec_drop(peer);vec_drop(v);return 0;}
    let pushed_peer:bool=vec_try_push(&mut peer,11);
    if pushed_peer {} else {vec_drop(peer);vec_drop(v);return 0;}
    let w:Vec<u8> = enrich(v);
    let count:u64=inspect(&w);
    let code:u64=score(count);
    vec_drop(w);
    vec_drop(peer);
    return code;
}