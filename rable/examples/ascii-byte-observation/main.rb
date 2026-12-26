// Independent bounded observation fixture for ASCII uppercase.
// This effect CFG deliberately expresses the mapping using only its existing
// equality/assignment operations; it does not call an ordinary MIR helper.
#[verified]
fn main() -> u8 effects [Io]
    ensures { result == 0 || result == 1 || result == 2 || result == 3 }
{
    let mut byte:u8 = 0;
    let status:u8 = io_read_byte(&mut byte);
    let received:bool = status == 0;
    if received {
        let mut mapped:u8 = byte;
        let is_a:bool = byte == 97;
        if is_a { mapped = 65; }
        let is_b:bool = byte == 98;
        if is_b { mapped = 66; }
        let is_c:bool = byte == 99;
        if is_c { mapped = 67; }
        let is_d:bool = byte == 100;
        if is_d { mapped = 68; }
        let is_e:bool = byte == 101;
        if is_e { mapped = 69; }
        let is_f:bool = byte == 102;
        if is_f { mapped = 70; }
        let is_g:bool = byte == 103;
        if is_g { mapped = 71; }
        let is_h:bool = byte == 104;
        if is_h { mapped = 72; }
        let is_i:bool = byte == 105;
        if is_i { mapped = 73; }
        let is_j:bool = byte == 106;
        if is_j { mapped = 74; }
        let is_k:bool = byte == 107;
        if is_k { mapped = 75; }
        let is_l:bool = byte == 108;
        if is_l { mapped = 76; }
        let is_m:bool = byte == 109;
        if is_m { mapped = 77; }
        let is_n:bool = byte == 110;
        if is_n { mapped = 78; }
        let is_o:bool = byte == 111;
        if is_o { mapped = 79; }
        let is_p:bool = byte == 112;
        if is_p { mapped = 80; }
        let is_q:bool = byte == 113;
        if is_q { mapped = 81; }
        let is_r:bool = byte == 114;
        if is_r { mapped = 82; }
        let is_s:bool = byte == 115;
        if is_s { mapped = 83; }
        let is_t:bool = byte == 116;
        if is_t { mapped = 84; }
        let is_u:bool = byte == 117;
        if is_u { mapped = 85; }
        let is_v:bool = byte == 118;
        if is_v { mapped = 86; }
        let is_w:bool = byte == 119;
        if is_w { mapped = 87; }
        let is_x:bool = byte == 120;
        if is_x { mapped = 88; }
        let is_y:bool = byte == 121;
        if is_y { mapped = 89; }
        let is_z:bool = byte == 122;
        if is_z { mapped = 90; }
        let written:bool = io_write_byte(mapped);
        if written { return 0; }
        return 3;
    }
    return status;
}
