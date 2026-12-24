struct Slot { occupied: bool, generation: u16 }
#[verified] #[total]
fn bad(slot: Slot) -> Slot
    requires { slot.generation == 65535 }
{
    return new Slot { occupied: true, generation: slot.generation + 1 };
}
