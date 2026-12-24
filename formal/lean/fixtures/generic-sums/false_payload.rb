enum Result<T,E> { Ok(T), Err(E) }

#[total]
fn incorrect(r:Result<i64,bool>)->Result<i64,bool>
    requires { is_variant(r,Result::<i64,bool>::Ok) && payload(r,Result::<i64,bool>::Ok,0)==7 }
    ensures { is_variant(result,Result::<i64,bool>::Ok) && payload(result,Result::<i64,bool>::Ok,0)==8 }
{
    return r;
}
