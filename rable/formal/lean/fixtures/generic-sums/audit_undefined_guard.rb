enum Choice<T,E> { Ok(T), Err(E) }
#[total]
fn bad(x:Choice<i64,bool>)->bool
    requires { is_variant(x,Choice::<i64,bool>::Err) && payload(x,Choice::<i64,bool>::Err,0)==false }
    ensures { payload(old(x),Choice::<i64,bool>::Ok,0)==0 || result }
{
    return true;
}
