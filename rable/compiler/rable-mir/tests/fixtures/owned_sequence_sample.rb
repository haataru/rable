struct Sample<T> { tick:u64, reading:T }

#[verified]
fn main() -> Sample<u16> effects [Alloc]
ensures {
    result == new Sample<u16>{tick:9,reading:7} ||
    result == new Sample<u16>{tick:0,reading:0}
}
{
    let mut v:Vec<Sample<u16>> = vec_empty::<Sample<u16>>();
    let ready:bool = vec_try_reserve(&mut v,1);
    if ready {} else {
        vec_drop(v);
        return new Sample<u16>{tick:0,reading:0};
    }
    let item:Sample<u16> = new Sample<u16>{reading:7,tick:9};
    let pushed:bool = vec_try_push(&mut v,item);
    if pushed {} else {
        vec_drop(v);
        return new Sample<u16>{tick:0,reading:0};
    }
    let w:Vec<Sample<u16>> = v;
    let observed:Sample<u16> = vec_at(&w,0);
    vec_drop(w);
    return observed;
}
