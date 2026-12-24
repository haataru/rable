// Fixed arrays are passed by value. Mixed scalar/array calls establish one
// independently verified postcondition from the preceding proof.
#[verified]
#[total]
fn first(values: [u64; 7], enabled: bool) -> u64
    requires { enabled }
    ensures { result == old(values)[0] }
{
    return values[0];
}

#[verified]
#[total]
fn update_copy(values: [u64; 7], replacement: u64) -> u64
    ensures { result == replacement }
{
    let mut copy: [u64; 7] = values;
    copy[0] = replacement;
    return first(copy, true);
}

#[verified]
#[total]
fn main() -> i64
    ensures { result == 11 }
{
    let input: [u64; 7] = [7, 8, 9, 10, 11, 12, 13];
    let updated: u64 = update_copy(input, 19);
    if updated == 19 && input[0] == 7 {
        return 11;
    } else {
        return 1;
    }
}
