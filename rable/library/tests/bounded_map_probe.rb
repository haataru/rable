mod outcome;
mod bounded_map;
use crate::outcome::Option;
use crate::bounded_map::BoundedMap;
use crate::bounded_map::Put;
use crate::bounded_map::Removal;
use crate::bounded_map::empty;
use crate::bounded_map::get;
use crate::bounded_map::put;
use crate::bounded_map::remove;

#[verified]
#[total]
fn value_bits(x:i16) -> u64 { return cast::<u64>(cast::<i32>(x)+32768); }

#[verified]
#[total]
fn view<const N:u64>(m:BoundedMap<i16,const N>, key:u64, field:u64) -> u64
    requires { N <= 8 && m.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= m.used || m.keys[i] != m.keys[j]
    } } }
{
    if field == 0 { return m.used; }
    if field == 1 {
        let v = get::<i16,const N>(m,key);
        match v {
            Option::<i16>::Some(x) => { return value_bits(x); },
            Option::<i16>::None => { return 65536; },
        }
    }
    if field < 2+N { return m.keys[field-2]; }
    if field < 2+2*N { return value_bits(m.values[field-2-N]); }
    return 1024;
}

#[verified]
#[total]
fn view_put<const N:u64>(r:Put<i16,const N>, key:u64, field:u64) -> u64
    requires { N <= 8 && r.state.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= r.state.used || r.state.keys[i] != r.state.keys[j]
    } } }
{
    if field == 0 {
        if r.accepted { return 1; }
        return 0;
    }
    if field == 1 {
        if r.inserted { return 1; }
        return 0;
    }
    return view::<const N>(r.state,key,field-2);
}

#[verified]
#[total]
fn view_remove<const N:u64>(r:Removal<i16,const N>, key:u64, field:u64) -> u64
    requires { N <= 8 && r.state.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= r.state.used || r.state.keys[i] != r.state.keys[j]
    } } }
{
    if field == 0 {
        if r.removed { return 1; }
        return 0;
    }
    if field == 1 { return r.position; }
    if field == 2 { return value_bits(r.previous); }
    return view::<const N>(r.state,key,field-3);
}

#[verified]
#[total]
fn simulate<const N:u64>(keys:[u64;N], vals:[i16;N], a:u64,b:u64,c:u64,va:i16,vb:i16,vc:i16,sel:u64) -> u64
    requires { N <= 8 }
{
    let stage = sel/64;
    let field = sel%64;
    let start = empty::<i16,const N>(keys,vals);
    let r0 = put::<i16,const N>(start,a,va);
    if stage == 0 { return view_put::<const N>(r0,a,field); }
    let r1 = put::<i16,const N>(r0.state,b,vb);
    if stage == 1 { return view_put::<const N>(r1,b,field); }
    let r2 = put::<i16,const N>(r1.state,c,vc);
    if stage == 2 { return view_put::<const N>(r2,c,field); }
    let r3 = put::<i16,const N>(r2.state,a,42);
    if stage == 3 { return view_put::<const N>(r3,a,field); }
    let r4 = remove::<i16,const N>(r3.state,b,-99);
    if stage == 4 { return view_remove::<const N>(r4,b,field); }
    return view_remove::<const N>(remove::<i16,const N>(r4.state,b,-99),b,field);
}

#[verified]
#[total]
fn exercise(cap:u64,a:u64,b:u64,c:u64,va:i16,vb:i16,vc:i16,sel:u64) -> u64 {
    if cap == 0 { return simulate::<const 0>([],[],a,b,c,va,vb,vc,sel); }
    if cap == 1 { return simulate::<const 1>([99],[-77],a,b,c,va,vb,vc,sel); }
    if cap == 2 { return simulate::<const 2>([99,99],[-77,-77],a,b,c,va,vb,vc,sel); }
    if cap == 3 { return simulate::<const 3>([99,99,99],[-77,-77,-77],a,b,c,va,vb,vc,sel); }
    if cap == 8 { return simulate::<const 8>([99,99,99,99,99,99,99,99],[-77,-77,-77,-77,-77,-77,-77,-77],a,b,c,va,vb,vc,sel); }
    return 1024;
}
