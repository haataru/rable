//! Opt-in source chronology for parameterized fixed Copy calls. Reuses the
//! original expression, contract and assignment semantics, never codegen.
use super::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Event {
    Enter {
        id: usize,
        function: usize,
        args: Vec<Value>,
    },
    Requires {
        id: usize,
        index: usize,
    },
    Block {
        id: usize,
        block: usize,
        locals: Vec<Option<Value>>,
    },
    Check {
        id: usize,
        block: usize,
        statement: usize,
    },
    Assign {
        id: usize,
        block: usize,
        statement: usize,
        value: Value,
        before: Vec<Option<Value>>,
        after: Vec<Option<Value>>,
    },
    Call {
        id: usize,
        block: usize,
        statement: usize,
        callee: usize,
        args: Vec<Value>,
        before: Vec<Option<Value>>,
    },
    Destination {
        id: usize,
        block: usize,
        statement: usize,
        value: Value,
        after: Vec<Option<Value>>,
    },
    Branch {
        id: usize,
        block: usize,
        value: bool,
    },
    Return {
        id: usize,
        block: usize,
        value: Value,
        locals: Vec<Option<Value>>,
    },
}
#[derive(Clone, Copy)]
enum Types {
    OriginalCopy,
    DirectNominalCopy,
}
impl Types {
    fn accepts(self, ty: &Ty) -> bool {
        copy(ty)
            || matches!(self, Self::DirectNominalCopy)
                && match ty {
                    Ty::Enum { .. } => enum_variants(ty).is_some(),
                    Ty::Sum { .. } => ty.sum_layout().is_some_and(|layout| layout.scalar_only),
                    _ => false,
                }
    }
}
struct Trace<'a> {
    types: Types,
    ids: BTreeMap<&'a str, usize>,
    next: usize,
    events: Vec<Event>,
}
impl Trace<'_> {
    fn emit(&mut self, e: Event) -> Result<()> {
        if self.events.len() >= 16_384 {
            return Err(Stop::Limit);
        }
        self.events.push(e);
        Ok(())
    }
}
fn copy(t: &Ty) -> bool {
    match t {
        Ty::Record { fields, .. } => fields.iter().all(|(_, t)| copy(t)),
        Ty::Array(t, n) => *n <= 32 && copy(t),
        _ => t.is_integer() || *t == Ty::Bool,
    }
}
pub(crate) fn run(
    program: &Program,
    entry: &str,
    args: &[Value],
    mut fuel: u64,
) -> Result<(Value, Vec<Event>)> {
    run_with_budget(program, entry, args, &mut fuel)
}

/// Shared original execution with the caller's remaining source fuel.
/// The old trace API retains exactly the same budget and events.
pub(super) fn run_with_budget(
    program: &Program,
    entry: &str,
    args: &[Value],
    fuel: &mut u64,
) -> Result<(Value, Vec<Event>)> {
    run_with_types(program, entry, args, fuel, Types::OriginalCopy)
}

/// Separate source-only trace for direct scalar-payload sums and unit enums.
/// The original Copy and ranked trace entries keep their exact type policy.
pub(crate) fn run_nominal(
    program: &Program,
    entry: &str,
    args: &[Value],
    mut fuel: u64,
) -> Result<(Value, Vec<Event>)> {
    run_with_types(program, entry, args, &mut fuel, Types::DirectNominalCopy)
}

fn run_with_types(
    program: &Program,
    entry: &str,
    args: &[Value],
    fuel: &mut u64,
    types: Types,
) -> Result<(Value, Vec<Event>)> {
    if *fuel > 100_000 || program.functions.len() > 64 {
        return Err(Stop::Limit);
    }
    let names = call_graph(program)?;
    let f = names
        .get(entry)
        .ok_or_else(|| Stop::Trap("selected Copy source entry absent".into()))?;
    let mut trace = Trace {
        types,
        ids: program
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect(),
        next: 0,
        events: vec![],
    };
    let value = invoke(&names, f, args, fuel, &mut trace, 1)?;
    Ok((value, trace.events))
}
fn invoke(
    names: &Functions<'_>,
    f: &Function,
    args: &[Value],
    fuel: &mut u64,
    trace: &mut Trace<'_>,
    depth: usize,
) -> Result<Value> {
    if depth > 8
        || f.params.len() != args.len()
        || !trace.types.accepts(&f.ret)
        || f.locals.len() > 256
        || f.blocks.len() > 256
        || f.locals.iter().any(|l| !trace.types.accepts(&l.ty))
    {
        return trap("selected Copy source subset");
    }
    let id = trace.next;
    trace.next += 1;
    let function = *trace.ids.get(f.name.as_str()).ok_or(Stop::Limit)?;
    let mut slots = vec![None; f.locals.len()];
    for (&local, v) in f.params.iter().zip(args) {
        let home = slots.get_mut(local).ok_or(Stop::Limit)?;
        if home.is_some() {
            return trap("duplicate formal");
        }
        *home = Some(Data::import(v, &f.locals[local].ty)?);
    }
    let mut frame = Frame {
        f,
        entry: slots.clone(),
        slots,
        result: None,
        fuel,
    };
    trace.emit(Event::Enter {
        id,
        function,
        args: args.to_vec(),
    })?;
    for (index, e) in f.requires.iter().enumerate() {
        frame.check(e, "selected Copy requires false")?;
        trace.emit(Event::Requires { id, index })?;
    }
    let mut pc = f.entry;
    loop {
        frame.tick()?;
        let b = f.blocks.get(pc).ok_or(Stop::Limit)?;
        for inv in &b.invariants {
            frame.check(inv, "selected Copy invariant false")?;
        }
        trace.emit(Event::Block {
            id,
            block: pc,
            locals: copy_slots(&frame)?,
        })?;
        for (statement, s) in b.statements.iter().enumerate() {
            frame.tick()?;
            match s {
                Statement::Check { predicate, .. } => {
                    frame.check(predicate, "selected Copy check false")?;
                    trace.emit(Event::Check {
                        id,
                        block: pc,
                        statement,
                    })?;
                }
                Statement::Assign { place, value } => {
                    let before = copy_slots(&frame)?;
                    let value = frame.set(place, value, true)?.ok_or(Stop::Limit)?;
                    trace.emit(Event::Assign {
                        id,
                        block: pc,
                        statement,
                        value,
                        before,
                        after: copy_slots(&frame)?,
                    })?;
                }
                Statement::Call {
                    dest,
                    function,
                    args,
                } => {
                    let callee = *names.get(function.as_str()).ok_or(Stop::Limit)?;
                    let before = copy_slots(&frame)?;
                    let args = args
                        .iter()
                        .map(|arg| {
                            let (v, plan) = frame.eval_call_arg(arg)?;
                            if plan.is_some() {
                                return trap("selected Copy reference argument");
                            }
                            Ok(v)
                        })
                        .collect::<Result<Vec<_>>>()?;
                    if !args
                        .iter()
                        .zip(&callee.params)
                        .all(|(_, &p)| trace.types.accepts(&callee.locals[p].ty))
                    {
                        return trap("selected Copy callee formal");
                    }
                    trace.emit(Event::Call {
                        id,
                        block: pc,
                        statement,
                        callee: *trace.ids.get(function.as_str()).ok_or(Stop::Limit)?,
                        args: args.clone(),
                        before,
                    })?;
                    let value = invoke(names, callee, &args, frame.fuel, trace, depth + 1)?;
                    frame.slots[*dest] = Some(Data::import(&value, &callee.ret)?);
                    trace.emit(Event::Destination {
                        id,
                        block: pc,
                        statement,
                        value,
                        after: copy_slots(&frame)?,
                    })?;
                }
            }
        }
        match &b.terminator {
            Terminator::Goto(to) => pc = *to,
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let value = frame.eval(condition, Mode::Machine)?.boolean()?;
                trace.emit(Event::Branch {
                    id,
                    block: pc,
                    value,
                })?;
                pc = if value { *then_block } else { *else_block };
            }
            Terminator::Return(e) => {
                let data = frame.eval(e, Mode::Machine)?;
                let value = data.clone().export(&f.ret)?;
                frame.result = Some(data);
                for post in &f.ensures {
                    frame.check(post, "selected Copy ensures false")?;
                }
                trace.emit(Event::Return {
                    id,
                    block: pc,
                    value: value.clone(),
                    locals: copy_slots(&frame)?,
                })?;
                return Ok(value);
            }
            Terminator::Unreachable => return trap("selected Copy unreachable"),
        }
    }
}
