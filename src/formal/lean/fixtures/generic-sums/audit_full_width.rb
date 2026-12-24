enum Outcome<T,E> { Empty, Ok(T), Err(E) }
#[total]
fn replace<T,E>(x:Outcome<T,E>, v:E)->Outcome<T,E>
    requires { is_variant(x,Outcome::<T,E>::Ok) }
    ensures { result==Outcome::<T,E>::Err(v) }
{
    let mut copy:Outcome<T,E> = x;
    copy=Outcome::<T,E>::Err(v);
    return copy;
}
#[total]
fn identity<T,E>(x:Outcome<T,E>)->Outcome<T,E>
    ensures { result==old(x) }
{
    return x;
}
fn main()->u64 ensures { result==18446744073709551615 } {
    let source:Outcome<u64,bool> = Outcome::<u64,bool>::Ok(18446744073709551615);
    let error:Outcome<u64,bool> = replace::<u64,bool>(identity::<u64,bool>(source),false);
    assert(is_variant(error,Outcome::<u64,bool>::Err));
    assert(!payload(error,Outcome::<u64,bool>::Err,0));
    assert(source==Outcome::<u64,bool>::Ok(18446744073709551615));
    let phantom:Outcome<bool,i64> = identity::<bool,i64>(Outcome::<bool,i64>::Empty);
    assert(is_variant(phantom,Outcome::<bool,i64>::Empty));
    match source {
        Outcome::<u64,bool>::Empty => { return 0; },
        Outcome::<u64,bool>::Err(flag) => { if flag { return 1; } else { return 0; } },
        Outcome::<u64,bool>::Ok(v) => { return v; },
    }
}
