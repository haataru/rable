mod types;
mod library;
use crate::types::Option as Maybe;
use crate::types::Result as Outcome;
use crate::library::checked_bump;
use crate::library::lookup;

fn main()->i64 ensures { result==42 } {
    let result_value:Outcome<i64,bool> = checked_bump(39);
    let opt:Maybe<i64> = lookup([1,2],1);
    let mut total:i64=0;
    match result_value {
        Outcome::<i64,bool>::Ok(v) => { total=v; },
        Outcome::<i64,bool>::Err(e) => { total=0; },
    }
    match opt {
        Maybe::<i64>::None => { return total; },
        Maybe::<i64>::Some(v) => { return total+v; },
    }
}
