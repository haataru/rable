struct Slot { generation:u16 }
#[total]
fn wrong(cell:Slot)->u16
    requires { cell.generation == 65535 }
{
    return cell.generation + 1;
}
