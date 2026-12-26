// Closed logical proof fixture. Byte layout preparation is evidence-only.
struct Sample { tick:u64, reading:i16, active:bool, code:u8 }

#[verified]
fn main()->u8 effects [Alloc]
ensures { result==20 || result==21 || result==42 }
{
    let mut samples:Vec<Sample>=vec_empty::<Sample>();
    let ready:bool=vec_try_reserve(&mut samples,2);
    if ready {} else { vec_drop(samples); return 20; }
    let first:Sample=new Sample{tick:18446744073709551615,reading:-32768,active:true,code:42};
    let second:Sample=new Sample{tick:0,reading:32767,active:false,code:21};
    let added:bool=vec_try_push(&mut samples,first);
    if added {} else { vec_drop(samples); return 99; }
    let added_second:bool=vec_try_push(&mut samples,second);
    if added_second {} else { vec_drop(samples); return 99; }
    let full:bool=vec_try_push(&mut samples,first);
    if full { vec_drop(samples); return 99; } else {}
    let lower:bool=vec_try_reserve(&mut samples,1);
    if lower {} else { vec_drop(samples); return 99; }

    let mut peer:Vec<u16>=vec_empty::<u16>();
    let peer_ready:bool=vec_try_reserve(&mut peer,1);
    if peer_ready {
        let peer_added:bool=vec_try_push(&mut peer,65535);
        if peer_added {} else { vec_drop(peer); vec_drop(samples); return 99; }
    } else {}

    let mut copied:Sample=vec_at(&samples,0);
    copied=new Sample{tick:7,reading:-1,active:false,code:99};
    let grown:bool=vec_try_reserve(&mut samples,3);
    if grown {
        let third:bool=vec_try_push(&mut samples,copied);
        if third {} else { vec_drop(peer); vec_drop(samples); return 99; }
        let moved:Vec<Sample>=samples;
        let observed:Sample=vec_at(&moved,0);
        if observed.active {} else { vec_drop(peer); vec_drop(moved); return 99; }
        vec_drop(peer);
        vec_drop(moved);
        return observed.code;
    } else {
        let observed:Sample=vec_at(&samples,1);
        vec_drop(peer);
        vec_drop(samples);
        return observed.code;
    }
}
