//! Executable reference semantics. Worker 5 owns this crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value { I64(i64), U64(u64), Bool(bool), Unit, Array(Vec<Value>) }
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome { Returned(Value), Trapped(String), StepLimit }
pub fn execute(_program: &rable_mir::Program, _entry: &str, _args: &[Value], _fuel: u64) -> Outcome {
    Outcome::Trapped("semantics not implemented".into())
}
