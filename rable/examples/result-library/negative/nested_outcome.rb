struct Excursion { first:u64, above:bool }
enum BatchError { InvalidCount, InvertedBand }
enum Option<T> { None, Some(T) }
enum Result<T,E> { Ok(T), Err(E) }

// The source parses, but the ABI has no admitted nested sum payloads.
fn pass(x:Result<Option<Excursion>,BatchError>) -> Result<Option<Excursion>,BatchError> {
    return x;
}
fn main() -> u64 { return 0; }
