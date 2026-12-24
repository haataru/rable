#[verified]
fn main() -> i64
    ensures { result == 20 }
{
    let data: [i64; 4] = [10, 20, 30, 40];
    let mut start: u64 = 1;
    let mut end: u64 = 3;
    let s = &data[start..end];
    start = 0;
    end = 4;
    if s.len() == 2 && start == 0 && end == 4 {
        return s[0];
    } else {
        return 0;
    }
}
