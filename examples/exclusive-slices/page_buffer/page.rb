// Initialize an arbitrary admitted page fragment of up to eight words.
#[verified]
#[total]
fn fill(words: &mut [u16], value: u16)
    requires { (*words).len() <= 8 }
    ensures { (*words).len() == old(*words).len() }
    ensures { forall k: u64 in 0..(*words).len() { (*words)[k] == value } }
{
    let n: u64 = (*words).len();
    let mut i: u64 = 0;
    while i < n
        invariant { n == (*words).len() && n <= 8 && i <= n }
        invariant { forall k: u64 in 0..i { (*words)[k] == value } }
        decreases { n - i }
    {
        (*words)[i] = value;
        i = i + 1;
    }
}

#[verified]
#[total]
fn write_header(words: &mut [u16], marker: u16)
    requires { 0 < (*words).len() }
    ensures { (*words).len() == old(*words).len() }
    ensures { (*words)[0] == marker }
    ensures { forall k: u64 in 1..(*words).len() { (*words)[k] == old(*words)[k] } }
{
    (*words)[0] = marker;
}

// A two-step storage-page operation: initialize payload then stamp header.
// The exact frame postcondition on write_header is essential to composition.
#[verified]
#[total]
pub fn prepare(words: &mut [u16], marker: u16, value: u16)
    requires { 0 < (*words).len() && (*words).len() <= 8 }
    ensures { (*words).len() == old(*words).len() }
    ensures { (*words)[0] == marker }
    ensures { forall k: u64 in 1..(*words).len() { (*words)[k] == value } }
{
    fill(words, value);
    write_header(words, marker);
}
