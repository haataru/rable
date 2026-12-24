// Closed owned values use the same private ABI here as in ordinary functions.
struct Box<T> { value: T }
enum Maybe<T> { None, Some(T) }

#[verified] #[total]
fn identity<T>(x: T) -> T { return x; }

#[verified] #[total]
fn pass<T>(x: T) -> T { return identity::<T>(x); }

#[verified]
fn main() -> i64 {
    let a: [i64; 2] = pass::<[i64; 2]>([10, 32]);
    let b = pass::<Box<i64>>(new Box<i64> { value: a[1] });
    let packet = pass::<Maybe<Box<i64>>>(Maybe::<Box<i64>>::Some(b));
    match packet {
        Maybe::<Box<i64>>::Some(payload_value) => { return payload_value.value; },
        Maybe::<Box<i64>>::None => { return 0; },
    }
}
