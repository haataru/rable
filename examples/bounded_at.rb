// No heap or references: this specializes a checked accessor to four integers.
#[verified]
#[total]
fn at4(data: [i64; 4], i: i64) -> i64
    requires { i >= 0 }
    requires { i < 4 }
    ensures { result == data[i] }
{
    return data[i];
}

// A logical slice of the backing array, represented by (start, length).
// The proof must establish both start+i overflow safety and physical bounds.
#[verified]
#[total]
fn slice_at4(data: [i64; 4], start: i64, length: i64, i: i64) -> i64
    requires { 0 <= start && start <= 4 }
    requires { 0 <= length && length <= 4 - start }
    requires { 0 <= i && i < length }
    ensures { result == data[start + i] }
{
    return at4(data, start + i);
}

#[verified]
fn main() -> i64
    ensures { result == 7 }
{
    let toy: [i64; 4] = [2, 3, 5, 7];
    return slice_at4(toy, 2, 2, 1);
}
