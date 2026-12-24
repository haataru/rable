struct Slot { occupied: bool, generation: u16 }
#[verified]
fn main() -> bool {
    let a: Slot = new Slot { occupied: false, generation: 1 };
    let left: [Slot; 1] = [a];
    let right: [Slot; 1] = [a];
    return left == right;
}
