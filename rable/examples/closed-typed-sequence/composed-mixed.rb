struct Sample { valid:bool, reading:i16, code:u8 }
struct Peer { valid:bool, reading:i16, code:u8 }
#[verified]
fn alter(input:Vec<Sample>)->Vec<Sample> effects [Alloc]
ensures{proof_same_owner(result,old(input))}
ensures{
    (proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==[new Sample{valid:false,reading:32767,code:41}]) ||
    (proof_cap(result)==2 && proof_prefix(result)==[new Sample{valid:false,reading:32767,code:41}])
}
{
    let mut buffer:Vec<Sample>=input;
    let grown:bool=vec_try_reserve(&mut buffer,2);
    let next:Sample=new Sample{valid:false,reading:32767,code:41};
    match vec_try_replace(&mut buffer,18446744073709551615,next) {
        Option::<Sample>::Some(unexpected)=>{}, Option::<Sample>::None=>{},
    }
    match vec_try_replace(&mut buffer,0,next) {
        Option::<Sample>::Some(prior)=>{}, Option::<Sample>::None=>{},
    }
    return buffer;
}
#[verified]
fn main()->u8 effects [Alloc] ensures{result==17 || result==19 || result==41}
{
    let mut samples:Vec<Sample>=vec_empty::<Sample>();
    let mut peers:Vec<Peer>=vec_empty::<Peer>();
    let ready:bool=vec_try_reserve(&mut samples,1);
    if ready {} else {vec_drop(peers);vec_drop(samples);return 17;}
    let item:Sample=new Sample{valid:true,reading:-32768,code:173};
    let added:bool=vec_try_push(&mut samples,item);
    if added {} else {vec_drop(peers);vec_drop(samples);return 99;}
    let peer_ready:bool=vec_try_reserve(&mut peers,1);
    if peer_ready {} else {vec_drop(peers);vec_drop(samples);return 19;}
    let peer:Peer=new Peer{valid:true,reading:-32768,code:42};
    let saved:bool=vec_try_push(&mut peers,peer);
    if saved {} else {vec_drop(peers);vec_drop(samples);return 99;}
    let mut returned:Vec<Sample>=alter(samples);
    match vec_try_pop(&mut returned){
        Option::<Sample>::Some(item)=>{let code:u8=item.code;vec_drop(returned);vec_drop(peers);return code;},
        Option::<Sample>::None=>{vec_drop(returned);vec_drop(peers);return 99;},
    }
}
