// Proof/reference fixture. This is not yet a multi-frame native program.
struct Sample { valid:bool, reading:i16, code:u8 }

#[verified]
fn make_samples()->Vec<Sample> effects [Alloc]
ensures{proof_fresh_owner(result)}
ensures{proof_cap(result)==0 && proof_prefix(result)==[]}
{
    let fresh:Vec<Sample>=vec_empty::<Sample>();
    return fresh;
}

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
    let peer:Vec<Sample>=vec_empty::<Sample>();
    let mut samples:Vec<Sample>=make_samples();
    let ready:bool=vec_try_reserve(&mut samples,1);
    if ready {} else {vec_drop(samples);vec_drop(peer);return 17;}
    let item:Sample=new Sample{valid:true,reading:-32768,code:173};
    let added:bool=vec_try_push(&mut samples,item);
    if added {} else {vec_drop(samples);vec_drop(peer);return 99;}
    let expanded:Vec<Sample>=expand(samples);
    let observed:Sample=vec_at(&expanded,0);
    if observed.valid {} else {vec_drop(expanded);vec_drop(peer);return 99;}
    vec_drop(expanded);
    vec_drop(peer);
    return observed.code;
}
