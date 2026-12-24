struct Slot { occupied: bool, generation: u16 }
#[verified] #[total]
fn bad(slots: &mut [Slot; 2]) -> u16 {
    return (*slots)[0].generation;
}
