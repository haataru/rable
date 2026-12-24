enum Option<T> { None, Some(T) }
#[total]
fn wrong(x:Option<[u16;2]>) -> u16 {
    match x {
        Option::<[u16;3]>::None => { return 0; },
        Option::<[u16;2]>::Some(items) => { return items[0]; },
    }
}
