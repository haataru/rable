// A multi-node cycle is not a finite direct Copy sum.
enum LoopA { Stop, Next(LoopB) }
enum LoopB { Stop, Next(LoopA) }
fn main() -> i64 { return 0; }
