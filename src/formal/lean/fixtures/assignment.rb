// Matches RableModel.assignment_fixture.
#[verified]
fn main() -> i64 ensures { result == 9 } {
    let mut counter: i64 = 2;
    counter = counter + 1;
    return counter * counter;
}
