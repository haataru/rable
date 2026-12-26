enum Level1 { Empty, Next(Level2) }
enum Level2 { Empty, Next(Level3) }
enum Level3 { Empty, Next(Level4) }
enum Level4 { Empty, Next(Level5) }
enum Level5 { Empty, Next(Level6) }
enum Level6 { Empty, Next(Level7) }
enum Level7 { Empty, Next(Level8) }
enum Level8 { Empty, Next(Level9) }
enum Level9 { Empty, Value(u8) }
fn main() -> i64 { return 0; }
