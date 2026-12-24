enum Option<T> { None, Some(T) }
enum Result<T,E> { Ok(T), Err(E) }

#[total]
fn option_value(r:Option<i64>)->i64
    ensures { !is_variant(r,Option::<i64>::Some) || result==payload(r,Option::<i64>::Some,0) }
    ensures { !is_variant(r,Option::<i64>::None) || result==0 }
{
    match r {
        Option::<i64>::None => { return 0; },
        Option::<i64>::Some(v) => { return v; },
    }
}

#[total]
fn result_value(r:Result<i64,bool>)->i64
    ensures { !is_variant(r,Result::<i64,bool>::Ok) || result==payload(r,Result::<i64,bool>::Ok,0) }
    ensures { !is_variant(r,Result::<i64,bool>::Err) || payload(r,Result::<i64,bool>::Err,0) || result==0 }
    ensures { !is_variant(r,Result::<i64,bool>::Err) || !payload(r,Result::<i64,bool>::Err,0) || result==1 }
{
    match r {
        Result::<i64,bool>::Ok(v) => { return v; },
        Result::<i64,bool>::Err(flag) => { if flag { return 1; } else { return 0; } },
    }
}

fn main()->i64 ensures { result==42 } {
    let optional:Option<i64> = Option::<i64>::Some(1);
    let absent:Option<i64> = Option::<i64>::None;
    let err:Result<i64,bool> = Result::<i64,bool>::Err(false);
    let ok:Result<i64,bool> = Result::<i64,bool>::Ok(41);
    return option_value(optional)+option_value(absent)+result_value(err)+result_value(ok);
}
