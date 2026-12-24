// The bytes at offsets 1 and 2 form a big-endian unsigned payload length.
// Rable uses refined i64 values here rather than an implicit byte conversion.
#[verified]
#[total]
fn payload_length(header: [i64; 4]) -> i64
    requires { 0 <= header[1] && header[1] <= 255 }
    requires { 0 <= header[2] && header[2] <= 255 }
    ensures { 0 <= result && result <= 65535 }
    ensures { result == header[1] * 256 + header[2] }
{
    return header[1] * 256 + header[2];
}

#[verified]
fn main() -> i64
    ensures { result == 12 }
{
    let header: [i64; 4] = [1, 0, 12, 0];
    return payload_length(header);
}
