mod delimited;
mod temperature_line_transport;
use crate::delimited::Delimited;
use crate::delimited::empty;
use crate::delimited::feed;
use crate::delimited::finish;
use crate::delimited::reset;
use crate::temperature_line_transport::unpack_line_words;

#[verified]
#[total]
fn view<const N:u64>(r:Delimited<const N>, field:u64) -> u64 {
    if field < N { return cast::<u64>(r.bytes[field]); }
    if field == N { return r.used; }
    if field == N+1 {
        if r.overlong { return 1; }
        return 0;
    }
    if field == N+2 {
        if r.ready { return 1; }
        return 0;
    }
    return cast::<u64>(r.delimiter);
}

// The probe separates test ABI transport from the generic state operations.
#[verified]
#[total]
fn observed<const N:u64>(bytes:[u8;N], used:u64, overlong:bool, delimiter:u8, input:u64, field:u64) -> u64 {
    if input == 258 { return view::<const N>(empty::<const N>(bytes,delimiter),field); }
    if used > N || (overlong && used != N) || input > 257 { return 1024; }
    let mut at:u64 = 0;
    while at < N
        invariant { at <= N }
        invariant { forall k:u64 in 0..N { k >= at || k >= used || bytes[k] != delimiter } }
        invariant { forall k:u64 in 0..N { k >= at || k < used || bytes[k] == 0 } }
        decreases { N-at }
    {
        if at < used {
            if bytes[at] == delimiter { return 1024; }
        } else {
            if bytes[at] != 0 { return 1024; }
        }
        at = at+1;
    }
    if input == 257 {
        let r = new Delimited<const N>{bytes,used,overlong,delimiter,ready:true};
        return view::<const N>(reset::<const N>(r),field);
    }
    let s = new Delimited<const N>{bytes,used,overlong,delimiter,ready:false};
    if input == 256 { return view::<const N>(finish::<const N>(s),field); }
    return view::<const N>(feed::<const N>(s,cast::<u8>(input)),field);
}

#[verified]
#[total]
fn exercise(cap:u64, lo:u64, hi:u64, used:u64, overlong:bool, delimiter:u8, input:u64, field:u64) -> u64 {
    let a = unpack_line_words(lo,hi);
    if cap == 0 { return observed::<const 0>([],used,overlong,delimiter,input,field); }
    if cap == 1 { return observed::<const 1>([a[0]],used,overlong,delimiter,input,field); }
    if cap == 3 { return observed::<const 3>([a[0],a[1],a[2]],used,overlong,delimiter,input,field); }
    if cap == 8 {
        return observed::<const 8>([a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7]],used,overlong,delimiter,input,field);
    }
    if cap == 16 { return observed::<const 16>(a,used,overlong,delimiter,input,field); }
    return 1024;
}
