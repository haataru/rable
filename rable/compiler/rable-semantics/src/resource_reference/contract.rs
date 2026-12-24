//! Exact concrete specification terms, evaluated against actual entry and
//! return states rather than the symbolic proof engine.
use super::{
    BufferSnapshot, Completion, Fault, Frame, Machine, Old, Progress, Returned, Value, fault,
};
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use rable_mir::BinOp;
use rable_mir::resource_program::{ContractExpr, ContractKind, ScalarType, Snapshot};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
enum SpecValue {
    Int(BigInt),
    Bool(bool),
}

impl SpecValue {
    fn boolean(self) -> Progress<bool> {
        match self {
            Self::Bool(value) => Ok(value),
            _ => fault(Fault::UndefinedContract),
        }
    }

    fn index(self) -> Progress<usize> {
        match self {
            Self::Int(value) => value
                .to_usize()
                .ok_or(Completion::Fault(Fault::UndefinedContract)),
            Self::Bool(_) => fault(Fault::UndefinedContract),
        }
    }

    fn scalar(value: Value) -> Progress<Self> {
        match value {
            Value::U8(v) => Ok(Self::Int(v.into())),
            Value::U64(v) => Ok(Self::Int(v.into())),
            Value::Bool(v) => Ok(Self::Bool(v)),
            Value::Unit => fault(Fault::UndefinedContract),
        }
    }
}

fn binary(op: BinOp, left: SpecValue, right: SpecValue) -> Progress<SpecValue> {
    use BinOp::*;
    use SpecValue::*;
    match (left, right) {
        (Int(l), Int(r)) => match op {
            Add => Ok(Int(l + r)),
            Sub => Ok(Int(l - r)),
            Eq => Ok(Bool(l == r)),
            Ne => Ok(Bool(l != r)),
            Lt => Ok(Bool(l < r)),
            Le => Ok(Bool(l <= r)),
            Gt => Ok(Bool(l > r)),
            Ge => Ok(Bool(l >= r)),
            _ => fault(Fault::UndefinedContract),
        },
        (Bool(l), Bool(r)) => match op {
            Eq => Ok(Bool(l == r)),
            Ne => Ok(Bool(l != r)),
            And => Ok(Bool(l && r)),
            Or => Ok(Bool(l || r)),
            _ => fault(Fault::UndefinedContract),
        },
        _ => fault(Fault::UndefinedContract),
    }
}

struct Context<'a> {
    frame: &'a Frame,
    old: &'a Old,
    result: Option<Returned>,
    binders: BTreeMap<usize, usize>,
}

impl Context<'_> {
    fn snapshot(&self, machine: &mut Machine<'_>, source: Snapshot) -> Progress<BufferSnapshot> {
        match source {
            Snapshot::Current(local) => {
                let id = machine.access(self.frame, local, false)?;
                machine.snapshot(id)
            }
            Snapshot::Old(local) => {
                let value = self
                    .old
                    .owners
                    .get(&local)
                    .ok_or(Completion::Fault(Fault::UndefinedContract))?;
                machine.charge(value.bytes.len() as u64 + 1)?;
                Ok(value.clone())
            }
            Snapshot::Result => match self.result {
                Some(Returned::Owner(id)) => machine.snapshot(id),
                _ => fault(Fault::UndefinedContract),
            },
        }
    }

    fn eval(&mut self, machine: &mut Machine<'_>, expr: &ContractExpr) -> Progress<SpecValue> {
        machine.charge(1)?;
        use ContractKind::*;
        let value = match &expr.kind {
            U8(v) => SpecValue::Int((*v).into()),
            U64(v) => SpecValue::Int((*v).into()),
            Bool(v) => SpecValue::Bool(*v),
            Scalar(local) => SpecValue::scalar(self.frame.scalar(*local)?)?,
            OldScalar(local) => SpecValue::scalar(
                *self
                    .old
                    .scalars
                    .get(local)
                    .ok_or(Completion::Fault(Fault::UndefinedContract))?,
            )?,
            ResultScalar => match self.result {
                Some(Returned::Scalar(v)) => SpecValue::scalar(v)?,
                _ => return fault(Fault::UndefinedContract),
            },
            Binder(local) => SpecValue::Int(
                (*self
                    .binders
                    .get(local)
                    .ok_or(Completion::Fault(Fault::UndefinedContract))?)
                .into(),
            ),
            Len(owner) => SpecValue::Int(self.snapshot(machine, *owner)?.bytes.len().into()),
            Cap(owner) => SpecValue::Int(self.snapshot(machine, *owner)?.capacity.into()),
            At { owner, index } => {
                let i = self.eval(machine, index)?.index()?;
                let s = self.snapshot(machine, *owner)?;
                SpecValue::Int(
                    (*s.bytes
                        .get(i)
                        .ok_or(Completion::Fault(Fault::UndefinedContract))?)
                    .into(),
                )
            }
            Binary { op, left, right } => {
                let left = self.eval(machine, left)?;
                // The right side of a false conjunction or true disjunction
                // is outside its definedness guard.
                match (*op, &left) {
                    (BinOp::And, SpecValue::Bool(false)) => SpecValue::Bool(false),
                    (BinOp::Or, SpecValue::Bool(true)) => SpecValue::Bool(true),
                    _ => binary(*op, left, self.eval(machine, right)?)?,
                }
            }
            Not(expr) => SpecValue::Bool(!self.eval(machine, expr)?.boolean()?),
            Forall {
                binder,
                lo,
                hi,
                body,
            } => {
                let lo = self.eval(machine, lo)?.index()?;
                let hi = self.eval(machine, hi)?.index()?;
                if lo > hi
                    || hi > rable_mir::resource_program::MAX_CAPACITY as usize
                    || self.binders.contains_key(binder)
                {
                    return fault(Fault::UndefinedContract);
                }
                let mut all = true;
                for i in lo..hi {
                    self.binders.insert(*binder, i);
                    // Every in-range instance must be defined, even after
                    // one instance has already made this predicate false.
                    let instance = self.eval(machine, body);
                    self.binders.remove(binder);
                    all &= instance?.boolean()?;
                }
                SpecValue::Bool(all)
            }
        };
        match (&value, expr.ty) {
            (SpecValue::Bool(_), ScalarType::Bool)
            | (SpecValue::Int(_), ScalarType::U8 | ScalarType::U64) => Ok(value),
            _ => fault(Fault::UndefinedContract),
        }
    }
}

impl Machine<'_> {
    pub(super) fn contracts(
        &mut self,
        frame: &Frame,
        old: &Old,
        result: Option<Returned>,
        clauses: &[ContractExpr],
        violation: Fault,
    ) -> Progress<()> {
        let mut context = Context {
            frame,
            old,
            result,
            binders: BTreeMap::new(),
        };
        for clause in clauses {
            if !context.eval(self, clause)?.boolean()? {
                return fault(violation);
            }
        }
        Ok(())
    }
}
