// Transfer a populated typed owner to a checked helper and receive that
// exact same owner. The initialized prefix is preserved on growth or denial.
struct Sample { valid:bool, reading:i16, code:u8 }

#[verified]
fn expand(input:Vec<Sample>)->Vec<Sample> effects [Alloc]
ensures{proof_same_owner(result,old(input))}
ensures{
    (proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_prefix(old(input))) ||
    (proof_cap(result)==2 && proof_prefix(result)==proof_prefix(old(input)))
}
{
    let mut buffer:Vec<Sample>=input;
    let grown:bool=vec_try_reserve(&mut buffer,2);
    return buffer;
}

#[verified]
fn main()->u8 effects [Alloc]
ensures{result==17 || result==173}
{
    let mut samples:Vec<Sample>=vec_empty::<Sample>();
    let ready:bool=vec_try_reserve(&mut samples,1);
    if ready {} else {vec_drop(samples);return 17;}
    let item:Sample=new Sample{valid:true,reading:-32768,code:173};
    let added:bool=vec_try_push(&mut samples,item);
    if added {} else {vec_drop(samples);return 99;}
    let expanded:Vec<Sample>=expand(samples);
    let observed:Sample=vec_at(&expanded,0);
    if observed.valid {} else {vec_drop(expanded);return 99;}
    vec_drop(expanded);
    return observed.code;
}
