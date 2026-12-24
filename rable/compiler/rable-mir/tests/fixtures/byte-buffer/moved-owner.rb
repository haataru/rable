#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 42 || result == 0 }
{
    let mut original: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut original, 1);
    let mut moved: Vec<u8> = original;
    if reserved {
        let pushed: bool = vec_try_push(&mut moved, 42);
        if pushed {
            let final_owner: Vec<u8> = moved;
            let value: u8 = vec_at(&final_owner, 0);
            vec_drop(final_owner);
            return value;
        }
    }
    vec_drop(moved);
    return 0;
}
