mod temperature_line_compact;
use crate::temperature_line_compact::compact_line_status;

#[verified]
#[total]
fn exercise(code:u64) -> u8 {
    return compact_line_status(code);
}
