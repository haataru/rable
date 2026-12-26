mod outcome;
mod bounded_map;
mod temperature_tracker;
mod temperature_bank;
use crate::temperature_bank::SensorBank;
use crate::temperature_bank::Registration;
use crate::temperature_bank::Reading;
use crate::temperature_bank::new_bank;
use crate::temperature_bank::register;
use crate::temperature_bank::record;

#[verified]
#[total]
fn cell<const N:u64>(s:SensorBank<const N>, field:u64) -> u64
    requires { N <= 8 && s.states.used <= N }
{
    if field == 0 { return s.states.used; }
    if field <= N { return s.states.keys[field-1]; }
    if field <= 2*N {
        return cast::<u64>(cast::<i16>(s.states.values[field-1-N])+128);
    }
    return 1024;
}

#[verified]
#[total]
fn registration<const N:u64>(r:Registration<const N>, field:u64) -> u64
    requires { N <= 8 && r.state.states.used <= N }
{
    if field == 0 { return cast::<u64>(r.status); }
    return cell::<const N>(r.state,field-1);
}

#[verified]
#[total]
fn reading<const N:u64>(r:Reading<const N>, field:u64) -> u64
    requires { N <= 8 && r.state.states.used <= N }
{
    if field == 0 {
        let mut flags:u64 = 0;
        if r.found { flags = flags+1; }
        if r.opened { flags = flags+2; }
        if r.closed { flags = flags+4; }
        return flags;
    }
    return cell::<const N>(r.state,field-1);
}

#[verified]
#[total]
fn simulate<const N:u64>(keys:[u64;N], vals:[i8;N], a:u64,b:u64,c:u64,x:i16,y:i16,sel:u64) -> u64
    requires { N <= 8 }
{
    let stage = sel/32;
    let field = sel%32;
    let s = new_bank::<const N>(20,80,keys,vals);
    let r0 = register::<const N>(s,a);
    if stage == 0 { return registration::<const N>(r0,field); }
    let r1 = register::<const N>(r0.state,b);
    if stage == 1 { return registration::<const N>(r1,field); }
    let r2 = record::<const N>(r1.state,a,x);
    if stage == 2 { return reading::<const N>(r2,field); }
    let r3 = register::<const N>(r2.state,a);
    if stage == 3 { return registration::<const N>(r3,field); }
    let r4 = record::<const N>(r3.state,b,y);
    if stage == 4 { return reading::<const N>(r4,field); }
    let r5 = register::<const N>(r4.state,c);
    if stage == 5 { return registration::<const N>(r5,field); }
    let r6 = record::<const N>(r5.state,a,y);
    if stage == 6 { return reading::<const N>(r6,field); }
    let r7 = record::<const N>(r6.state,b,x);
    if stage == 7 { return reading::<const N>(r7,field); }
    let r8 = record::<const N>(r7.state,c,81);
    return reading::<const N>(r8,field);
}

#[verified]
#[total]
fn exercise(cap:u64,a:u64,b:u64,c:u64,x:i16,y:i16,sel:u64) -> u64 {
    if cap == 0 { return simulate::<const 0>([],[],a,b,c,x,y,sel); }
    if cap == 1 { return simulate::<const 1>([99],[127],a,b,c,x,y,sel); }
    if cap == 2 { return simulate::<const 2>([99,99],[127,127],a,b,c,x,y,sel); }
    if cap == 3 { return simulate::<const 3>([99,99,99],[127,127,127],a,b,c,x,y,sel); }
    if cap == 8 { return simulate::<const 8>([99,99,99,99,99,99,99,99],[127,127,127,127,127,127,127,127],a,b,c,x,y,sel); }
    return 1024;
}
