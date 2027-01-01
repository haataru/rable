use crate::Value;
mod selected_copy_rank;
mod selected_copy_trace;
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};
use rable_mir::{
    BinOp as B, CheckKind, Expr, ExprKind as E, Function, MAX_SHARED_SLICE_LEN, Place, Program,
    Statement, Terminator, Ty, UnOp,
};
pub use selected_copy_rank::{
    EdgeKind as RankedCopyEdgeKind, EdgeVisit as RankedCopyEdgeVisit,
    FunctionScope as RankedCopyFunctionScope, Graph as RankedCopyGraph,
    RankVisit as RankedCopyRankVisit, RankedCopyScope, RankedTrace as RankedCopyTrace,
    SourceEdge as RankedCopySourceEdge,
};
pub use selected_copy_trace::Event as SelectedCopySourceEvent;
pub(crate) use selected_copy_trace::{
    run as run_selected_copy_trace, run_nominal as run_selected_nominal_copy_trace,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[cfg(test)]
mod exclusive_window_fixture;

#[derive(Debug)]
pub(crate) enum Stop {
    Limit,
    Trap(String),
}
type Result<T> = std::result::Result<T, Stop>;
fn trap<T>(reason: &str) -> Result<T> {
    Err(Stop::Trap(reason.into()))
}

/// Number operations in Spec mode act in Z, *including intermediates*. An
/// expression's MIR annotation still constrains its sort, not its magnitude.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Data {
    Int(BigInt),
    Bool(bool),
    Unit,
    Array(Vec<Data>),
    ArrayReference {
        ty: Ty,
        elements: Vec<Data>,
    },
    SliceReference {
        ty: Ty,
        elements: Vec<Data>,
    },
    // An unsized view is only a transient result of dereference for
    // Index or Len; never a source local, value argument or result.
    Slice(Vec<Data>),
    Record {
        ty: Ty,
        fields: Vec<Data>,
    },
    Enum {
        ty: Ty,
        tag: usize,
    },
    Sum {
        ty: Ty,
        tag: usize,
        fields: Vec<Data>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Spec,
    Machine,
}

fn numeric(ty: &Ty) -> bool {
    ty.is_integer()
}
fn fits(n: &BigInt, ty: &Ty) -> bool {
    ty.integer_bounds()
        .is_some_and(|(lo, hi)| n >= &BigInt::from(lo) && n <= &BigInt::from(hi))
}
fn bitwise_shape(op: B, result: &Ty, left: &Ty, right: &Ty) -> Result<()> {
    if !numeric(left)
        || result != left
        || if matches!(op, B::Shl | B::Shr) {
            right != &Ty::U64
        } else {
            right != left
        }
    {
        return trap("bitwise operand type mismatch");
    }
    Ok(())
}
fn finite_word(value: BigInt, ty: &Ty) -> Result<u64> {
    if !fits(&value, ty) {
        return trap("bitwise operand out of range");
    }
    if ty.is_signed_integer() {
        Ok(value
            .to_i64()
            .ok_or_else(|| Stop::Trap("bitwise operand out of range".into()))? as u64)
    } else {
        value
            .to_u64()
            .ok_or_else(|| Stop::Trap("bitwise operand out of range".into()))
    }
}
fn interpret_word(word: u64, ty: &Ty) -> Result<Data> {
    let width = ty
        .integer_width()
        .ok_or_else(|| Stop::Trap("bitwise operand type mismatch".into()))?;
    let shift = 64 - width;
    let value = if ty.is_signed_integer() {
        BigInt::from(((word << shift) as i64) >> shift)
    } else {
        BigInt::from((word << shift) >> shift)
    };
    Ok(Data::Int(value))
}
fn valid_index(ty: &Ty) -> bool {
    matches!(ty, Ty::I64 | Ty::U64)
}
fn record_fields(ty: &Ty) -> Option<(&str, &[(String, Ty)])> {
    let Ty::Record { name, fields } = ty else {
        return None;
    };
    // Shared layout validates the bounded recursive nominal tree, not
    // value typing. Data import, construction and projection still
    // independently compare each exact type and immediate field index.
    ty.record_layout()?;
    Some((name.as_str(), fields.as_slice()))
}
fn contains_record(ty: &Ty) -> bool {
    match ty {
        Ty::Record { .. } => true,
        Ty::Array(elem, _) => contains_record(elem),
        _ => false,
    }
}
/// A scalar array keeps its original extent policy. An owned record
/// array additionally requires the bounded recursive layout, even when
/// its length is zero. No array-valued elements or reference elements.
fn valid_owned_array(ty: &Ty) -> bool {
    matches!(ty, Ty::Array(elem, _) if aggregate_scalar(elem))
        || ty.owned_record_array_layout().is_some()
}
fn enum_variants(ty: &Ty) -> Option<(&str, &[String])> {
    let Ty::Enum { name, variants } = ty else {
        return None;
    };
    if name.is_empty() || variants.is_empty() || variants.len() > 16 {
        return None;
    }
    let mut names = BTreeSet::new();
    if variants
        .iter()
        .any(|name| name.is_empty() || !names.insert(name))
    {
        return None;
    }
    Some((name.as_str(), variants.as_slice()))
}
type SumVariants = [(String, Vec<Ty>)];
fn sum_layout(ty: &Ty) -> Option<(&str, &SumVariants, usize)> {
    let Ty::Sum { name, variants } = ty else {
        return None;
    };
    // Shared layout validates every declared payload, including inactive
    // and zero-word owned arrays. The reference value keeps only the
    // selected variant's recursively typed, independently copied values.
    let layout = ty.sum_layout()?;
    Some((name.as_str(), variants.as_slice(), layout.words))
}
fn aggregate_sum(ty: &Ty) -> bool {
    matches!(ty, Ty::Sum { .. }) && ty.sum_layout().is_none_or(|layout| !layout.scalar_only)
}
fn sum_payload_types(ty: &Ty, tag: usize) -> Result<&[Ty]> {
    let Some((_, variants, _)) = sum_layout(ty) else {
        return trap("invalid sum layout");
    };
    variants
        .get(tag)
        .map(|(_, types)| types.as_slice())
        .ok_or_else(|| Stop::Trap("sum variant out of range".into()))
}
fn contains_enum(ty: &Ty) -> bool {
    match ty {
        Ty::Enum { .. } | Ty::Sum { .. } => true,
        Ty::Array(elem, _) | Ty::Ref { inner: elem, .. } => contains_enum(elem),
        Ty::Record { fields, .. } => fields.iter().any(|(_, field)| contains_enum(field)),
        _ => false,
    }
}
/// Logical slice bounds must refer to a fixed scalar backing array, and
/// offset/length/index annotations are u64. The expressions themselves are
/// evaluated over mathematical integers in Spec mode.
fn slice_backing_length(
    result: &Ty,
    base: &Expr,
    start: &Expr,
    len: &Expr,
    index: &Expr,
) -> Result<usize> {
    let Ty::Array(elem, n) = &base.ty else {
        return trap("slice index type mismatch");
    };
    if !aggregate_scalar(elem)
        || elem.as_ref() != result
        || [start, len, index].iter().any(|e| e.ty != Ty::U64)
    {
        return trap("slice index type mismatch");
    }
    Ok(*n)
}
fn contains_ref(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { .. } => true,
        Ty::Array(elem, _) | Ty::Slice(elem) => contains_ref(elem),
        Ty::Record { fields, .. } => fields.iter().any(|(_, field)| contains_ref(field)),
        Ty::Sum { variants, .. } => variants
            .iter()
            .any(|(_, fields)| fields.iter().any(contains_ref)),
        _ => false,
    }
}
fn contains_slice(ty: &Ty) -> bool {
    match ty {
        Ty::Slice(_) => true,
        Ty::Array(elem, _) | Ty::Ref { inner: elem, .. } => contains_slice(elem),
        Ty::Record { fields, .. } => fields.iter().any(|(_, field)| contains_slice(field)),
        Ty::Sum { variants, .. } => variants
            .iter()
            .any(|(_, fields)| fields.iter().any(contains_slice)),
        _ => false,
    }
}
fn valid_ref(ty: &Ty) -> bool {
    ty.borrowed_array().is_some() || ty.borrowed_slice().is_some()
}
/// Exact referent type of an ABI-admissible reference, never a host pointer.
fn borrowed_inner(ty: &Ty) -> Option<&Ty> {
    if !valid_ref(ty) {
        return None;
    }
    match ty {
        Ty::Ref { inner, .. } => Some(inner),
        _ => None,
    }
}
fn valid_slice_elements(elements: &[Data], element: &Ty) -> bool {
    aggregate_scalar(element)
        && elements.len() <= MAX_SHARED_SLICE_LEN
        && elements
            .iter()
            .all(|v| check_sort(v, element, Mode::Machine))
}
fn check_sort(d: &Data, ty: &Ty, mode: Mode) -> bool {
    match (d, ty) {
        (Data::Int(n), t) if numeric(t) => mode == Mode::Spec || fits(n, t),
        (Data::Bool(_), Ty::Bool) | (Data::Unit, Ty::Unit) => true,
        (
            Data::ArrayReference {
                ty: stored,
                elements,
            },
            Ty::Ref { .. },
        ) if stored == ty => ty.borrowed_array().is_some_and(|(element, n, _)| {
            elements.len() == n
                && elements
                    .iter()
                    .all(|v| check_sort(v, element, Mode::Machine))
        }),
        (
            Data::SliceReference {
                ty: stored,
                elements,
            },
            Ty::Ref { .. },
        ) if stored == ty => ty
            .borrowed_slice()
            .is_some_and(|(element, _)| valid_slice_elements(elements, element)),
        (Data::Slice(elements), Ty::Slice(element)) => valid_slice_elements(elements, element),
        (Data::Enum { ty: stored, tag }, Ty::Enum { .. }) if stored == ty => {
            enum_variants(ty).is_some_and(|(_, variants)| *tag < variants.len())
        }
        (
            Data::Sum {
                ty: stored,
                tag,
                fields,
            },
            Ty::Sum { .. },
        ) if stored == ty => sum_payload_types(ty, *tag).is_ok_and(|layout| {
            fields.len() == layout.len()
                && fields
                    .iter()
                    .zip(layout)
                    .all(|(value, field_ty)| check_sort(value, field_ty, mode))
        }),
        (Data::Record { ty: stored, fields }, Ty::Record { .. }) if stored == ty => {
            record_fields(ty).is_some_and(|(_, layout)| {
                fields.len() == layout.len()
                    && fields
                        .iter()
                        .zip(layout)
                        .all(|(value, (_, ty))| check_sort(value, ty, mode))
            })
        }
        (Data::Array(v), Ty::Array(t, n)) => {
            valid_owned_array(ty) && v.len() == *n && v.iter().all(|i| check_sort(i, t, mode))
        }
        _ => false,
    }
}
// Independent comparison of the two complete evaluated value trees.
// The domain is already checked by the expression boundary. No access
// to inactive payloads or backing storage is implied by equality.
fn owned_value_eq(a: &Data, b: &Data, ty: &Ty, fuel: &mut u64) -> Result<bool> {
    *fuel = fuel.checked_sub(1).ok_or(Stop::Limit)?;
    match (a, b, ty) {
        (Data::Int(x), Data::Int(y), t) if numeric(t) => Ok(x == y),
        (Data::Bool(x), Data::Bool(y), Ty::Bool) => Ok(x == y),
        (
            Data::Record { ty: ta, fields: a },
            Data::Record { ty: tb, fields: b },
            Ty::Record { .. },
        ) if ta == ty && tb == ty => {
            let (_, fields) = record_fields(ty)
                .ok_or_else(|| Stop::Trap("invalid ghost equality record layout".into()))?;
            if a.len() != fields.len() || b.len() != fields.len() {
                return trap("ghost equality record shape mismatch");
            }
            let mut same = true;
            for ((x, y), (_, field)) in a.iter().zip(b).zip(fields) {
                same &= owned_value_eq(x, y, field, fuel)?;
            }
            Ok(same)
        }
        (Data::Array(a), Data::Array(b), Ty::Array(elem, n))
            if valid_owned_array(ty) && a.len() == *n && b.len() == *n =>
        {
            let mut same = true;
            for (x, y) in a.iter().zip(b) {
                same &= owned_value_eq(x, y, elem, fuel)?;
            }
            Ok(same)
        }
        _ => trap("ghost equality value shape/type mismatch"),
    }
}

impl Data {
    fn int(self) -> Result<BigInt> {
        match self {
            Self::Int(n) => Ok(n),
            _ => trap("integer required"),
        }
    }
    fn boolean(self) -> Result<bool> {
        match self {
            Self::Bool(b) => Ok(b),
            _ => trap("boolean required"),
        }
    }
    fn index(self) -> Result<usize> {
        self.int()?
            .to_usize()
            .ok_or_else(|| Stop::Trap("index out of range".into()))
    }
    fn import(v: &Value, ty: &Ty) -> Result<Self> {
        Ok(match (v, ty) {
            (Value::I8(x), Ty::I8) => Self::Int((*x).into()),
            (Value::I16(x), Ty::I16) => Self::Int((*x).into()),
            (Value::I32(x), Ty::I32) => Self::Int((*x).into()),
            (Value::I64(x), Ty::I64) => Self::Int((*x).into()),
            (Value::U8(x), Ty::U8) => Self::Int((*x).into()),
            (Value::U16(x), Ty::U16) => Self::Int((*x).into()),
            (Value::U32(x), Ty::U32) => Self::Int((*x).into()),
            (Value::U64(x), Ty::U64) => Self::Int((*x).into()),
            (Value::Bool(x), Ty::Bool) => Self::Bool(*x),
            (Value::Unit, Ty::Unit) => Self::Unit,
            (Value::SharedSlice(a), Ty::Ref { mutable: false, .. })
            | (Value::ExclusiveSlice(a), Ty::Ref { mutable: true, .. }) => {
                let Some((element, mutable)) = ty.borrowed_slice() else {
                    return trap("shared slice argument type mismatch");
                };
                if a.len() > MAX_SHARED_SLICE_LEN {
                    return trap(slice_cap_error(mutable));
                }
                Self::SliceReference {
                    ty: ty.clone(),
                    elements: a
                        .iter()
                        .map(|x| Self::import(x, element))
                        .collect::<Result<_>>()?,
                }
            }
            (Value::SharedArray(a), Ty::Ref { mutable: false, .. })
            | (Value::ExclusiveArray(a), Ty::Ref { mutable: true, .. }) => {
                let Some((element, n, _)) = ty.borrowed_array() else {
                    return trap("unsupported shared reference shape");
                };
                if a.len() != n {
                    return trap("shared array argument shape mismatch");
                }
                Self::ArrayReference {
                    ty: ty.clone(),
                    elements: a
                        .iter()
                        .map(|x| Self::import(x, element))
                        .collect::<Result<_>>()?,
                }
            }
            (Value::Enum { name, variant }, Ty::Enum { .. }) => {
                let Some((expected, variants)) = enum_variants(ty) else {
                    return trap("invalid enum layout");
                };
                if name != expected {
                    return trap("enum argument type mismatch");
                }
                let Some(tag) = variants.iter().position(|v| v == variant) else {
                    return trap("unknown enum variant");
                };
                Self::Enum {
                    ty: ty.clone(),
                    tag,
                }
            }
            (
                Value::Sum {
                    name,
                    variant,
                    fields,
                },
                Ty::Sum { .. },
            ) => {
                let Some((expected, variants, _)) = sum_layout(ty) else {
                    return trap("invalid sum layout");
                };
                if name != expected {
                    return trap("sum argument type mismatch");
                }
                let Some(tag) = variants.iter().position(|(v, _)| v == variant) else {
                    return trap("unknown sum variant");
                };
                let layout = sum_payload_types(ty, tag)?;
                if fields.len() != layout.len() {
                    return trap("sum argument payload shape mismatch");
                }
                Self::Sum {
                    ty: ty.clone(),
                    tag,
                    fields: fields
                        .iter()
                        .zip(layout)
                        .map(|(value, field_ty)| Self::import(value, field_ty))
                        .collect::<Result<_>>()?,
                }
            }
            (Value::Record { name, fields }, Ty::Record { .. }) => {
                let Some((expected, layout)) = record_fields(ty) else {
                    return trap("invalid record layout");
                };
                if name != expected || fields.len() != layout.len() {
                    return trap("record argument type mismatch");
                }
                Self::Record {
                    ty: ty.clone(),
                    fields: fields
                        .iter()
                        .zip(layout)
                        .map(|(value, (_, field_ty))| Self::import(value, field_ty))
                        .collect::<Result<_>>()?,
                }
            }
            (Value::Array(a), Ty::Array(t, n)) if a.len() == *n && valid_owned_array(ty) => {
                Self::Array(
                    a.iter()
                        .map(|x| Self::import(x, t))
                        .collect::<Result<_>>()?,
                )
            }
            _ => return trap("argument type mismatch"),
        })
    }
    fn export(self, ty: &Ty) -> Result<Value> {
        Ok(match (self, ty) {
            (Self::Int(n), Ty::I8) => Value::I8(
                n.to_i8()
                    .ok_or_else(|| Stop::Trap("i8 out of range".into()))?,
            ),
            (Self::Int(n), Ty::I16) => Value::I16(
                n.to_i16()
                    .ok_or_else(|| Stop::Trap("i16 out of range".into()))?,
            ),
            (Self::Int(n), Ty::I32) => Value::I32(
                n.to_i32()
                    .ok_or_else(|| Stop::Trap("i32 out of range".into()))?,
            ),
            (Self::Int(n), Ty::I64) => Value::I64(
                n.to_i64()
                    .ok_or_else(|| Stop::Trap("i64 out of range".into()))?,
            ),
            (Self::Int(n), Ty::U8) => Value::U8(
                n.to_u8()
                    .ok_or_else(|| Stop::Trap("u8 out of range".into()))?,
            ),
            (Self::Int(n), Ty::U16) => Value::U16(
                n.to_u16()
                    .ok_or_else(|| Stop::Trap("u16 out of range".into()))?,
            ),
            (Self::Int(n), Ty::U32) => Value::U32(
                n.to_u32()
                    .ok_or_else(|| Stop::Trap("u32 out of range".into()))?,
            ),
            (Self::Int(n), Ty::U64) => Value::U64(
                n.to_u64()
                    .ok_or_else(|| Stop::Trap("u64 out of range".into()))?,
            ),
            (Self::Bool(b), Ty::Bool) => Value::Bool(b),
            (Self::Unit, Ty::Unit) => Value::Unit,
            // Reference snapshots cross only the abstract internal call
            // boundary; exclusive final referents are explicit effects.
            // Program results cannot expose a reference.
            (
                Self::ArrayReference {
                    ty: stored,
                    elements,
                },
                Ty::Ref { .. },
            ) if stored == *ty => {
                let Some((element, n, mutable)) = ty.borrowed_array() else {
                    return trap("unsupported shared reference shape");
                };
                if elements.len() != n {
                    return trap("shared array argument shape mismatch");
                }
                let values = elements
                    .into_iter()
                    .map(|x| x.export(element))
                    .collect::<Result<_>>()?;
                if mutable {
                    Value::ExclusiveArray(values)
                } else {
                    Value::SharedArray(values)
                }
            }
            (
                Self::SliceReference {
                    ty: stored,
                    elements,
                },
                Ty::Ref { .. },
            ) if stored == *ty => {
                let Some((element, mutable)) = ty.borrowed_slice() else {
                    return trap("shared slice argument type mismatch");
                };
                if elements.len() > MAX_SHARED_SLICE_LEN {
                    return trap(slice_cap_error(mutable));
                }
                let values = elements
                    .into_iter()
                    .map(|v| v.export(element))
                    .collect::<Result<_>>()?;
                if mutable {
                    Value::ExclusiveSlice(values)
                } else {
                    Value::SharedSlice(values)
                }
            }
            (Self::Enum { ty: stored, tag }, Ty::Enum { .. }) if stored == *ty => {
                let Some((name, variants)) = enum_variants(ty) else {
                    return trap("invalid enum layout");
                };
                let Some(variant) = variants.get(tag) else {
                    return trap("enum variant out of range");
                };
                Value::Enum {
                    name: name.into(),
                    variant: variant.clone(),
                }
            }
            (
                Self::Sum {
                    ty: stored,
                    tag,
                    fields,
                },
                Ty::Sum { .. },
            ) if stored == *ty => {
                let Some((name, variants, _)) = sum_layout(ty) else {
                    return trap("invalid sum layout");
                };
                let Some((variant, layout)) = variants.get(tag) else {
                    return trap("sum variant out of range");
                };
                if fields.len() != layout.len() {
                    return trap("sum result payload shape mismatch");
                }
                Value::Sum {
                    name: name.into(),
                    variant: variant.clone(),
                    fields: fields
                        .into_iter()
                        .zip(layout)
                        .map(|(value, field_ty)| value.export(field_ty))
                        .collect::<Result<_>>()?,
                }
            }
            (Self::Record { ty: stored, fields }, Ty::Record { .. }) if stored == *ty => {
                let Some((name, layout)) = record_fields(ty) else {
                    return trap("invalid record layout");
                };
                if fields.len() != layout.len() {
                    return trap("record result type mismatch");
                }
                Value::Record {
                    name: name.into(),
                    fields: fields
                        .into_iter()
                        .zip(layout)
                        .map(|(value, (_, field_ty))| value.export(field_ty))
                        .collect::<Result<_>>()?,
                }
            }
            (Self::Array(a), Ty::Array(t, n)) if a.len() == *n && valid_owned_array(ty) => {
                Value::Array(a.into_iter().map(|x| x.export(t)).collect::<Result<_>>()?)
            }
            _ => return trap("result type mismatch"),
        })
    }
}

struct Frame<'a, 'fuel> {
    f: &'a Function,
    slots: Vec<Option<Data>>,
    entry: Vec<Option<Data>>,
    result: Option<Data>,
    fuel: &'fuel mut u64,
}
impl Frame<'_, '_> {
    fn tick(&mut self) -> Result<()> {
        *self.fuel = self.fuel.checked_sub(1).ok_or(Stop::Limit)?;
        Ok(())
    }
    fn local_ty(&self, id: usize) -> Result<&Ty> {
        self.f
            .locals
            .get(id)
            .map(|l| &l.ty)
            .ok_or_else(|| Stop::Trap("unknown local".into()))
    }
    /// Compute the slice interval and snapshot together. Call effects keep
    /// these exact captured coordinates; never reevaluate a coordinate
    /// expression after the callee has changed the owner.
    fn borrow_slice(
        &mut self,
        ty: &Ty,
        local: usize,
        start: &Expr,
        len: &Expr,
    ) -> Result<(Data, usize, usize)> {
        let n = validate_slice_borrow(self.f, ty, local, start, len)?;
        let (_, mutable) = ty
            .borrowed_slice()
            .ok_or_else(|| Stop::Trap("shared slice borrow type mismatch".into()))?;
        let start = self.eval(start, Mode::Machine)?.int()?;
        let len = self.eval(len, Mode::Machine)?.int()?;
        let zero = BigInt::zero();
        let extent = slice_extent_error(mutable);
        if start < zero || len < zero || &start + &len > BigInt::from(n) {
            return trap(extent);
        }
        if len > BigInt::from(MAX_SHARED_SLICE_LEN) {
            return trap(slice_cap_error(mutable));
        }
        let s = start.to_usize().ok_or_else(|| Stop::Trap(extent.into()))?;
        let l = len.to_usize().ok_or_else(|| Stop::Trap(extent.into()))?;
        let end = s.checked_add(l).ok_or_else(|| Stop::Trap(extent.into()))?;
        let Some(Data::Array(elements)) = self.slots.get(local).and_then(Option::as_ref) else {
            return trap(if mutable {
                "uninitialized exclusive slice owner"
            } else {
                "uninitialized shared slice owner"
            });
        };
        let elements = elements
            .get(s..end)
            .ok_or_else(|| Stop::Trap(extent.into()))?
            .to_vec();
        let data = Data::SliceReference {
            ty: ty.clone(),
            elements,
        };
        if !check_sort(&data, ty, Mode::Machine) {
            return trap("slice borrow element type mismatch");
        }
        Ok((data, s, l))
    }
    /// Project the immediate parent's active sequence, never its original
    /// backing extent. Evaluate the captured coordinates exactly once and
    /// retain the original parent extent for any exclusive writeback.
    fn borrow_subslice(
        &mut self,
        ty: &Ty,
        parent: usize,
        start: &Expr,
        len: &Expr,
        mutable: bool,
    ) -> Result<ProjectedSubslice> {
        validate_subslice(self.f, ty, parent, start, len, mutable)?;
        let tag = subslice_tag(mutable);
        let extent = format!("{tag} extent out of bounds");
        let start = self.eval(start, Mode::Machine)?.int()?;
        let len = self.eval(len, Mode::Machine)?.int()?;
        let Some(Data::SliceReference {
            ty: parent_ty,
            elements,
        }) = self.slots.get(parent).and_then(Option::as_ref)
        else {
            return trap(&format!("uninitialized {tag} parent"));
        };
        if parent_ty != ty || elements.len() > MAX_SHARED_SLICE_LEN {
            return trap(&format!("{tag} parent type mismatch"));
        }
        let parent_len = elements.len();
        let zero = BigInt::zero();
        if start < zero || len < zero || &start + &len > BigInt::from(parent_len) {
            return trap(&extent);
        }
        let s = start.to_usize().ok_or_else(|| Stop::Trap(extent.clone()))?;
        let n = len.to_usize().ok_or_else(|| Stop::Trap(extent.clone()))?;
        let end = s.checked_add(n).ok_or_else(|| Stop::Trap(extent.clone()))?;
        let child = Data::SliceReference {
            ty: ty.clone(),
            elements: elements.get(s..end).ok_or(Stop::Trap(extent))?.to_vec(),
        };
        if !check_sort(&child, ty, Mode::Machine) {
            return trap(&format!("{tag} element type mismatch"));
        }
        Ok(ProjectedSubslice {
            child,
            start: s,
            len: n,
            parent_len,
        })
    }

    fn eval_call_arg(&mut self, arg: &Expr) -> Result<(Value, Option<CallWriteback>)> {
        if let E::BorrowSharedSubslice { parent, start, len } = &arg.kind {
            self.tick()?;
            let child = self.borrow_subslice(&arg.ty, *parent, start, len, false)?;
            return Ok((child.child.export(&arg.ty)?, None));
        }
        if let E::BorrowExclusiveSubslice { parent, start, len } = &arg.kind {
            self.tick()?;
            let projected = self.borrow_subslice(&arg.ty, *parent, start, len, true)?;
            let plan = CallWriteback::ParentSlice {
                local: *parent,
                start: projected.start,
                len: projected.len,
                parent_len: projected.parent_len,
            };
            return Ok((projected.child.export(&arg.ty)?, Some(plan)));
        }
        // BorrowSlice is evaluated exactly once, including its endpoint
        // expressions, and the same fuel tick as normal expression eval.
        if let E::BorrowSlice { local, start, len } = &arg.kind {
            self.tick()?;
            let (data, s, l) = self.borrow_slice(&arg.ty, *local, start, len)?;
            let plan = is_exclusive(&arg.ty).then_some(CallWriteback::OwnerSlice {
                local: *local,
                start: s,
                len: l,
            });
            return Ok((data.export(&arg.ty)?, plan));
        }
        let plan = if is_exclusive(&arg.ty) {
            Some(match arg.kind {
                E::Borrow {
                    mutable: true,
                    local,
                } => CallWriteback::OwnerArray(local),
                E::Local(local) => CallWriteback::Forwarded(local),
                _ => return trap("invalid exclusive call effect destination"),
            })
        } else {
            None
        };
        Ok((self.eval(arg, Mode::Machine)?.export(&arg.ty)?, plan))
    }
    fn apply_writeback(
        &mut self,
        writeback: CallWriteback,
        expected: &Ty,
        post: Value,
    ) -> Result<()> {
        if !is_exclusive(expected) {
            return trap("invalid exclusive call effect");
        }
        let data = Data::import(&post, expected)?;
        match (writeback, data) {
            (CallWriteback::OwnerArray(local), Data::ArrayReference { ty, elements }) => {
                if !self
                    .f
                    .locals
                    .get(local)
                    .is_some_and(|l| l.mutable && Some(&l.ty) == borrowed_inner(&ty))
                {
                    return trap("exclusive call owner type mismatch");
                }
                let Some(Data::Array(old)) = self.slots.get_mut(local).and_then(Option::as_mut)
                else {
                    return trap("uninitialized exclusive array owner");
                };
                if old.len() != elements.len() {
                    return trap("exclusive array effect length mismatch");
                }
                *old = elements;
            }
            (
                CallWriteback::OwnerSlice { local, start, len },
                Data::SliceReference { ty, elements },
            ) => {
                let Some((element, true)) = ty.borrowed_slice() else {
                    return trap("invalid exclusive slice effect");
                };
                if !self.f.locals.get(local).is_some_and(|l| {
                    l.mutable && matches!(&l.ty, Ty::Array(t,n) if t.as_ref()==element && *n<=256)
                }) {
                    return trap("exclusive slice effect owner type mismatch");
                }
                if elements.len() != len {
                    return trap("exclusive slice effect length mismatch");
                }
                let end = start
                    .checked_add(len)
                    .ok_or_else(|| Stop::Trap("exclusive slice effect extent mismatch".into()))?;
                let Some(Data::Array(owner)) = self.slots.get_mut(local).and_then(Option::as_mut)
                else {
                    return trap("uninitialized exclusive slice owner");
                };
                let segment = owner
                    .get_mut(start..end)
                    .ok_or_else(|| Stop::Trap("exclusive slice effect extent mismatch".into()))?;
                // Only the exact captured interval is updated, not the
                // entire owned backing array, including an empty view.
                segment.clone_from_slice(&elements);
            }
            (
                CallWriteback::ParentSlice {
                    local,
                    start,
                    len,
                    parent_len,
                },
                Data::SliceReference { ty, elements },
            ) => {
                if !self.f.params.contains(&local)
                    || self
                        .f
                        .locals
                        .get(local)
                        .is_none_or(|p| p.mutable || p.ty != ty)
                    || ty.borrowed_slice().is_none_or(|(_, mutable)| !mutable)
                {
                    return trap("exclusive subslice parent effect type mismatch");
                }
                let Some(Data::SliceReference {
                    ty: parent_ty,
                    elements: parent,
                }) = self.slots.get_mut(local).and_then(Option::as_mut)
                else {
                    return trap("missing exclusive subslice parent");
                };
                if *parent_ty != ty || parent.len() != parent_len || elements.len() != len {
                    return trap("exclusive subslice effect shape mismatch");
                }
                let end = start.checked_add(len).ok_or_else(|| {
                    Stop::Trap("exclusive subslice effect extent mismatch".into())
                })?;
                let child = parent.get_mut(start..end).ok_or_else(|| {
                    Stop::Trap("exclusive subslice effect extent mismatch".into())
                })?;
                // Recompose the original parent, not a shortened descriptor.
                // All cells outside this relative interval remain exact.
                child.clone_from_slice(&elements);
            }
            (CallWriteback::Forwarded(local), data) => {
                if self.local_ty(local)? != expected {
                    return trap("exclusive parameter effect type mismatch");
                }
                let slot = self
                    .slots
                    .get_mut(local)
                    .and_then(Option::as_mut)
                    .ok_or_else(|| Stop::Trap("missing forwarded exclusive parameter".into()))?;
                match (&*slot, &data) {
                    (
                        Data::ArrayReference { ty: a, elements: x },
                        Data::ArrayReference { ty: b, elements: y },
                    )
                    | (
                        Data::SliceReference { ty: a, elements: x },
                        Data::SliceReference { ty: b, elements: y },
                    ) if a == b && x.len() == y.len() => {}
                    _ => return trap("exclusive forwarded effect shape mismatch"),
                }
                *slot = data;
            }
            _ => return trap("invalid exclusive call effect"),
        }
        Ok(())
    }
    fn eval(&mut self, e: &Expr, mode: Mode) -> Result<Data> {
        self.tick()?;
        let data = match &e.kind {
            E::BorrowExclusiveSubslice { .. } => {
                return trap("exclusive subslice outside executable direct call");
            }
            E::BorrowSharedSubslice { .. } => {
                return trap("shared subslice outside executable direct call");
            }
            E::BorrowSlice { local, start, len } => {
                if mode != Mode::Machine {
                    return trap("shared slice borrow outside executable call");
                }
                self.borrow_slice(&e.ty, *local, start, len)?.0
            }
            E::Int(i) => {
                let n = BigInt::from(*i);
                if !fits(&n, &e.ty) {
                    return trap("integer literal outside representation");
                }
                Data::Int(n)
            }
            E::Bool(b) => Data::Bool(*b),
            E::Unit => Data::Unit,
            E::Local(i) | E::Old(i) => {
                if self.local_ty(*i)? != &e.ty {
                    return trap("local type mismatch");
                }
                let s = match &e.kind {
                    E::Old(_) if mode == Mode::Spec => &self.entry,
                    E::Old(_) => return trap("old only allowed in specification"),
                    _ => &self.slots,
                };
                s.get(*i)
                    .and_then(Option::as_ref)
                    .cloned()
                    .ok_or_else(|| Stop::Trap("uninitialized local".into()))?
            }
            E::Result if mode == Mode::Spec && e.ty == self.f.ret => self
                .result
                .clone()
                .ok_or_else(|| Stop::Trap("result unavailable".into()))?,
            E::Result => return trap("invalid result expression"),
            E::EnumVariant(tag) => {
                let Some((_, variants)) = enum_variants(&e.ty) else {
                    return trap("invalid enum constructor type");
                };
                if *tag >= variants.len() {
                    return trap("enum variant out of range");
                }
                Data::Enum {
                    ty: e.ty.clone(),
                    tag: *tag,
                }
            }
            E::SumVariant { variant, fields } => {
                let layout = sum_payload_types(&e.ty, *variant)?;
                if fields.len() != layout.len()
                    || fields.iter().zip(layout).any(|(x, ty)| &x.ty != ty)
                {
                    return trap("sum constructor payload type mismatch");
                }
                Data::Sum {
                    ty: e.ty.clone(),
                    tag: *variant,
                    fields: fields
                        .iter()
                        .map(|x| self.eval(x, mode))
                        .collect::<Result<_>>()?,
                }
            }
            E::SumTag(base) => {
                if e.ty != Ty::U64 || sum_layout(&base.ty).is_none() {
                    return trap("invalid sum tag projection");
                }
                let Data::Sum { ty, tag, .. } = self.eval(base, mode)? else {
                    return trap("invalid sum tag projection");
                };
                if ty != base.ty {
                    return trap("sum tag projection type mismatch");
                }
                Data::Int(tag.into())
            }
            E::SumField {
                base,
                variant,
                field,
            } => {
                let layout = sum_payload_types(&base.ty, *variant)?;
                let Some(field_ty) = layout.get(*field) else {
                    return trap("sum payload field index out of range");
                };
                if field_ty != &e.ty {
                    return trap("sum payload field type mismatch");
                }
                let Data::Sum { ty, tag, fields } = self.eval(base, mode)? else {
                    return trap("invalid sum payload projection");
                };
                if ty != base.ty {
                    return trap("sum payload projection type mismatch");
                }
                // This guard is intrinsic, not an optional executable check:
                // even mathematical contracts cannot inspect inactive fields.
                if tag != *variant {
                    return trap("sum payload variant mismatch");
                }
                fields
                    .get(*field)
                    .cloned()
                    .ok_or_else(|| Stop::Trap("sum payload field index out of range".into()))?
            }
            E::Record(xs) => {
                let Some((_, layout)) = record_fields(&e.ty) else {
                    return trap("invalid record layout");
                };
                if xs.len() != layout.len() || xs.iter().zip(layout).any(|(x, (_, ty))| &x.ty != ty)
                {
                    return trap("record field type mismatch");
                }
                Data::Record {
                    ty: e.ty.clone(),
                    fields: xs
                        .iter()
                        .map(|x| self.eval(x, mode))
                        .collect::<Result<_>>()?,
                }
            }
            E::Field(base, index) => {
                let Some((_, layout)) = record_fields(&base.ty) else {
                    return trap("invalid record projection");
                };
                let Some((_, field_ty)) = layout.get(*index) else {
                    return trap("record field index out of range");
                };
                if field_ty != &e.ty {
                    return trap("record field type mismatch");
                }
                let Data::Record { ty, fields } = self.eval(base, mode)? else {
                    return trap("invalid record projection");
                };
                if ty != base.ty {
                    return trap("record projection type mismatch");
                }
                fields
                    .get(*index)
                    .cloned()
                    .ok_or_else(|| Stop::Trap("record field index out of range".into()))?
            }
            E::Array(xs) => {
                let Ty::Array(elem, n) = &e.ty else {
                    return trap("array expression type mismatch");
                };
                if !valid_owned_array(&e.ty)
                    || *n != xs.len()
                    || xs.iter().any(|x| &x.ty != elem.as_ref())
                {
                    return trap("expression type mismatch");
                }
                Data::Array(
                    xs.iter()
                        .map(|x| self.eval(x, mode))
                        .collect::<Result<_>>()?,
                )
            }
            E::Len(a) => match self.eval(a, mode)? {
                Data::Array(xs) | Data::Slice(xs) if e.ty == Ty::U64 => Data::Int(xs.len().into()),
                _ => return trap("length of non-array"),
            },
            E::SliceIndex {
                base,
                start,
                len,
                index,
            } => {
                if mode != Mode::Spec {
                    return trap("logical slice index outside specification");
                }
                let backing_len = slice_backing_length(&e.ty, base, start, len, index)?;
                let backing = self.eval(base, mode)?;
                let start = self.eval(start, mode)?.int()?;
                let len = self.eval(len, mode)?.int()?;
                let index = self.eval(index, mode)?.int()?;
                let zero = BigInt::zero();
                let bound = BigInt::from(backing_len);
                let addr = &start + &index;
                // Both the borrowed interval and its relative index must
                // be valid. A legal absolute index alone is insufficient.
                // Computing the sums in Z cannot wrap a bad interval.
                if start < zero
                    || len < zero
                    || index < zero
                    || &start + &len > bound
                    || index >= len
                    || addr >= bound
                {
                    return trap("slice index out of bounds");
                }
                let offset = addr
                    .to_usize()
                    .ok_or_else(|| Stop::Trap("slice index out of bounds".into()))?;
                let Data::Array(values) = backing else {
                    return trap("slice index type mismatch");
                };
                values
                    .get(offset)
                    .cloned()
                    .ok_or_else(|| Stop::Trap("slice index out of bounds".into()))?
            }
            E::Index(a, i) => {
                let dynamic = matches!(&a.ty, Ty::Slice(_));
                if dynamic {
                    validate_slice_index(&e.ty, a, i)?;
                } else if !valid_index(&i.ty)
                    || !matches!(&a.ty,Ty::Array(elem,_) if elem.as_ref()==&e.ty)
                {
                    return trap("index expression type mismatch");
                }
                let v = self.eval(a, mode)?;
                let i = self.eval(i, mode)?.int()?;
                if dynamic {
                    let Data::Slice(xs) = v else {
                        return trap("shared slice index type mismatch");
                    };
                    let E::Deref(reference) = &a.kind else {
                        return trap("shared slice index type mismatch");
                    };
                    let (_, mutable) = reference
                        .ty
                        .borrowed_slice()
                        .ok_or_else(|| Stop::Trap("shared slice index type mismatch".into()))?;
                    let ix = i
                        .to_usize()
                        .filter(|n| *n < xs.len())
                        .ok_or_else(|| Stop::Trap(slice_index_error(mutable).into()))?;
                    xs[ix].clone()
                } else {
                    let ix = i
                        .to_usize()
                        .ok_or_else(|| Stop::Trap("index out of range".into()))?;
                    let Data::Array(xs) = v else {
                        return trap("index of non-array");
                    };
                    xs.get(ix)
                        .cloned()
                        .ok_or_else(|| Stop::Trap("index out of bounds".into()))?
                }
            }
            E::Borrow { mutable, local } => {
                if mode != Mode::Machine
                    || e.ty.borrowed_array().is_none_or(|(_, _, m)| m != *mutable)
                    || borrowed_inner(&e.ty) != Some(self.local_ty(*local)?)
                    || (*mutable && !self.f.locals[*local].mutable)
                {
                    return trap("invalid shared array borrow");
                }
                let Some(Data::Array(elements)) = self.slots.get(*local).and_then(Option::as_ref)
                else {
                    return trap("uninitialized shared array owner");
                };
                Data::ArrayReference {
                    ty: e.ty.clone(),
                    elements: elements.clone(),
                }
            }
            E::Deref(base) => {
                if borrowed_inner(&base.ty) != Some(&e.ty) {
                    return trap("shared array dereference type mismatch");
                }
                match self.eval(base, mode)? {
                    Data::ArrayReference { ty, elements }
                        if ty == base.ty && matches!(e.ty, Ty::Array(..)) =>
                    {
                        Data::Array(elements)
                    }
                    Data::SliceReference { ty, elements }
                        if ty == base.ty && matches!(e.ty, Ty::Slice(_)) =>
                    {
                        Data::Slice(elements)
                    }
                    _ => return trap("invalid shared array dereference"),
                }
            }
            E::Cast(operand) => {
                if !numeric(&operand.ty) || !numeric(&e.ty) {
                    return trap("integer cast type mismatch");
                }
                // Evaluate the source according to the surrounding context:
                // machine arithmetic is checked at its *source* width; pure
                // arithmetic is mathematical. The conversion itself always
                // demands target representability, even inside a contract.
                let value = self.eval(operand, mode)?.int()?;
                if !fits(&value, &e.ty) {
                    return trap("cast target out of range");
                }
                Data::Int(value)
            }
            E::Fits { ty, value } => {
                if !numeric(ty) || !numeric(&value.ty) || mode != Mode::Spec {
                    return trap("invalid Fits expression");
                }
                Data::Bool(fits(&self.eval(value, Mode::Spec)?.int()?, ty))
            }
            E::Unary(op, x) => {
                let d = self.eval(x, mode)?;
                match op {
                    UnOp::Neg if x.ty == e.ty && e.ty.is_signed_integer() => Data::Int(-d.int()?),
                    UnOp::Not if x.ty == Ty::Bool && e.ty == Ty::Bool => Data::Bool(!d.boolean()?),
                    UnOp::BitNot if x.ty == e.ty && numeric(&x.ty) => {
                        interpret_word(!finite_word(d.int()?, &x.ty)?, &e.ty)?
                    }
                    _ => return trap("unary operand type mismatch"),
                }
            }
            E::ValueEq(x, y) => {
                if mode != Mode::Spec
                    || e.ty != Ty::Bool
                    || x.ty != y.ty
                    || !x.ty.proof_value_equality()
                {
                    return trap(
                        "owned value equality requires exact same admitted type in a specification",
                    );
                }
                let left = self.eval(x, mode)?;
                let right = self.eval(y, mode)?;
                Data::Bool(owned_value_eq(&left, &right, &x.ty, self.fuel)?)
            }
            E::Binary(op, x, y) => {
                let left = self.eval(x, mode)?;
                match op {
                    B::And => Data::Bool(left.boolean()? && self.eval(y, mode)?.boolean()?),
                    B::Or => Data::Bool(left.boolean()? || self.eval(y, mode)?.boolean()?),
                    B::Eq | B::Ne => {
                        if x.ty != y.ty
                            || contains_record(&x.ty)
                            || contains_ref(&x.ty)
                            || aggregate_sum(&x.ty)
                        {
                            return trap("equality type mismatch");
                        }
                        let eq = left == self.eval(y, mode)?;
                        Data::Bool(if *op == B::Eq { eq } else { !eq })
                    }
                    B::BitAnd | B::BitOr | B::BitXor | B::Shl | B::Shr => {
                        bitwise_shape(*op, &e.ty, &x.ty, &y.ty)?;
                        let a = finite_word(left.int()?, &x.ty)?;
                        let right = self.eval(y, mode)?.int()?;
                        let word = match op {
                            B::Shl | B::Shr => {
                                let width = x.ty.integer_width().ok_or_else(|| {
                                    Stop::Trap("bitwise operand type mismatch".into())
                                })?;
                                let count = right
                                    .to_u32()
                                    .filter(|n| *n < width)
                                    .ok_or_else(|| Stop::Trap("shift count out of range".into()))?;
                                if *op == B::Shl {
                                    a << count
                                } else if x.ty.is_signed_integer() {
                                    ((a as i64) >> count) as u64
                                } else {
                                    a >> count
                                }
                            }
                            _ => {
                                let b = finite_word(right, &y.ty)?;
                                match op {
                                    B::BitAnd => a & b,
                                    B::BitOr => a | b,
                                    B::BitXor => a ^ b,
                                    _ => return trap("invalid bitwise operator"),
                                }
                            }
                        };
                        interpret_word(word, &e.ty)?
                    }
                    _ => {
                        if x.ty != y.ty || !numeric(&x.ty) {
                            return trap("integer operand type mismatch");
                        }
                        let arithmetic = matches!(op, B::Add | B::Sub | B::Mul | B::Div | B::Rem);
                        if (arithmetic && e.ty != x.ty) || (!arithmetic && e.ty != Ty::Bool) {
                            return trap("integer result type mismatch");
                        }
                        let a = left.int()?;
                        let b = self.eval(y, mode)?.int()?;
                        match op {
                            B::Lt => Data::Bool(a < b),
                            B::Le => Data::Bool(a <= b),
                            B::Gt => Data::Bool(a > b),
                            B::Ge => Data::Bool(a >= b),
                            B::Add => Data::Int(a + b),
                            B::Sub => Data::Int(a - b),
                            B::Mul => Data::Int(a * b),
                            B::Div | B::Rem => {
                                if b.is_zero() {
                                    return trap("division by zero");
                                }
                                if mode == Mode::Machine
                                    && x.ty.is_signed_integer()
                                    && x.ty
                                        .integer_bounds()
                                        .is_some_and(|(lo, _)| a == BigInt::from(lo))
                                    && b == BigInt::from(-1)
                                {
                                    return trap("signed division overflow");
                                }
                                Data::Int(if *op == B::Div { a / b } else { a % b })
                            }
                            _ => return trap("invalid arithmetic operator"),
                        }
                    }
                }
            }
            E::Quantifier {
                universal,
                local,
                lower,
                upper,
                body,
            } => {
                if mode != Mode::Spec {
                    return trap("quantifier outside specification");
                }
                let binder_ty = self.local_ty(*local)?.clone();
                if !numeric(&binder_ty) || lower.ty != binder_ty || upper.ty != binder_ty {
                    return trap("invalid quantifier bounds");
                }
                let mut i = self.eval(lower, mode)?.int()?;
                let end = self.eval(upper, mode)?.int()?;
                let saved = self.slots[*local].take();
                let mut truth = *universal;
                while i < end {
                    self.tick()?;
                    self.slots[*local] = Some(Data::Int(i.clone()));
                    let p = self.eval(body, mode)?.boolean()?;
                    if p != *universal {
                        truth = p;
                        break;
                    }
                    i += 1;
                }
                self.slots[*local] = saved;
                Data::Bool(truth)
            }
        };
        if !check_sort(&data, &e.ty, mode) {
            return trap("expression type mismatch or machine integer overflow");
        }
        Ok(data)
    }

    fn check(&mut self, e: &Expr, label: &str) -> Result<()> {
        if self.eval(e, Mode::Spec)?.boolean()? {
            Ok(())
        } else {
            trap(label)
        }
    }
    fn validate_exclusive_store(&self, local: usize, index: &Ty, value: &Ty) -> Result<()> {
        validate_exclusive_store(self.f, local, index, value)
    }
    fn set(&mut self, place: &Place, value: &Expr, capture_rhs: bool) -> Result<Option<Value>> {
        let v = self.eval(value, Mode::Machine)?;
        let rhs = if capture_rhs {
            Some(v.clone().export(&value.ty)?)
        } else {
            None
        };
        match place {
            Place::Local(id) => {
                if contains_ref(&value.ty)
                    || contains_slice(&value.ty)
                    || self.local_ty(*id)? != &value.ty
                {
                    return trap("assignment type mismatch");
                }
                self.slots[*id] = Some(v);
            }
            Place::Field { local, path } => {
                validate_owned_field_store(self.f, *local, path, &value.ty)?;
                let expected = self.local_ty(*local)?.clone();
                let Some(root) = self.slots.get_mut(*local).and_then(Option::as_mut) else {
                    return trap("uninitialized record field owner");
                };
                if !check_sort(root, &expected, Mode::Machine) {
                    return trap("record field owner value type mismatch");
                }
                // v was fully evaluated before any mutation. The selected
                // child is an owned value, even if v came from the same
                // record or a sibling projection.
                replace_record_path(root, &expected, path, v)?;
            }
            Place::FieldIndex { local, path, index } => {
                let extent =
                    validate_owned_field_index(self.f, *local, path, &index.ty, &value.ty)?;
                // RHS v is already completely evaluated. Relative index
                // evaluation precedes loading the current owned field.
                let ix = self
                    .eval(index, Mode::Machine)?
                    .int()?
                    .to_usize()
                    .filter(|i| *i < extent)
                    .ok_or_else(|| Stop::Trap("record array field index out of bounds".into()))?;
                let expected = self.local_ty(*local)?.clone();
                let Some(root) = self.slots.get_mut(*local).and_then(Option::as_mut) else {
                    return trap("uninitialized record field owner");
                };
                if !check_sort(root, &expected, Mode::Machine) {
                    return trap("record field owner value type mismatch");
                }
                let child = record_path_mut(root, &expected, path)?;
                let Data::Array(cells) = child else {
                    return trap("record array field value type mismatch");
                };
                if cells.len() != extent {
                    return trap("record array field value type mismatch");
                }
                *cells
                    .get_mut(ix)
                    .ok_or_else(|| Stop::Trap("record array field index out of bounds".into()))? =
                    v;
            }
            Place::DerefIndex { local, index } => {
                self.validate_exclusive_store(*local, &index.ty, &value.ty)?;
                let expected = self.local_ty(*local)?.clone();
                let dynamic = expected.borrowed_slice().is_some();
                let reason = if dynamic {
                    slice_index_error(true)
                } else {
                    "index out of bounds"
                };
                let i = self
                    .eval(index, Mode::Machine)?
                    .int()?
                    .to_usize()
                    .ok_or_else(|| {
                        Stop::Trap(
                            if dynamic {
                                reason
                            } else {
                                "index out of range"
                            }
                            .into(),
                        )
                    })?;
                let (ty, elements) = match &mut self.slots[*local] {
                    Some(Data::ArrayReference { ty, elements }) if !dynamic => (ty, elements),
                    Some(Data::SliceReference { ty, elements }) if dynamic => (ty, elements),
                    _ => return trap("uninitialized exclusive reference"),
                };
                if *ty != expected {
                    return trap("exclusive reference store type mismatch");
                }
                *elements
                    .get_mut(i)
                    .ok_or_else(|| Stop::Trap(reason.into()))? = v;
            }
            Place::Index { local, index } => {
                let owner_ty = self.local_ty(*local)?.clone();
                if contains_record(&owner_ty) || contains_record(&value.ty) {
                    validate_record_array_store(self.f, *local, &index.ty, &value.ty)?;
                }
                if !valid_index(&index.ty) {
                    return trap("index expression type mismatch");
                }
                let i = self.eval(index, Mode::Machine)?.index()?;
                match self.local_ty(*local)? {
                    Ty::Array(t, _) if **t == value.ty => {}
                    _ => return trap("index assignment type mismatch"),
                }
                let slot = &mut self.slots[*local];
                if contains_record(&owner_ty)
                    && slot
                        .as_ref()
                        .is_some_and(|data| !check_sort(data, &owner_ty, Mode::Machine))
                {
                    return trap("record array owner value type mismatch");
                }
                let Some(Data::Array(arr)) = slot else {
                    return trap("uninitialized array");
                };
                *arr.get_mut(i)
                    .ok_or_else(|| Stop::Trap("index out of bounds".into()))? = v;
            }
        }
        Ok(rhs)
    }
}

type Functions<'a> = BTreeMap<&'a str, &'a Function>;
const MAX_CALL_DEPTH: usize = 128;
const MAX_CALL_WORDS: usize = 32;
const MAX_ARRAY_WORDS: usize = 16;
const MAX_LOGICAL_PARAMS: usize = 512;
fn aggregate_scalar(t: &Ty) -> bool {
    t.is_integer() || *t == Ty::Bool
}
fn call_scalar(t: &Ty) -> bool {
    aggregate_scalar(t) || enum_variants(t).is_some()
}

fn argument_words(ty: &Ty) -> Option<usize> {
    if ty.borrowed_slice().is_some() {
        return Some(2);
    }
    if call_scalar(ty) || ty.borrowed_array().is_some() {
        return Some(1);
    }
    match ty {
        Ty::Array(elem, n) if aggregate_scalar(elem) && *n <= MAX_ARRAY_WORDS => Some(*n),
        Ty::Array(..) => ty.owned_record_array_layout().map(|layout| layout.words),
        Ty::Record { .. } => ty.record_layout().map(|layout| layout.words),
        Ty::Sum { .. } => sum_layout(ty).map(|(_, _, words)| words),
        _ => None,
    }
}

fn aggregate_result(ty: &Ty) -> bool {
    matches!(ty, Ty::Array(..) | Ty::Record { .. } | Ty::Sum { .. })
}
fn called_result(ty: &Ty) -> bool {
    *ty == Ty::Unit || call_scalar(ty) || (aggregate_result(ty) && argument_words(ty).is_some())
}
/// Validate only the source-level owned mutable place. The shared layout
/// helper establishes the exact terminal type; the interpreter does not
/// use its flattened offset to access a value tree.
fn owned_field_terminal<'a>(f: &'a Function, local: usize, path: &[usize]) -> Result<&'a Ty> {
    let Some(owner) = f.locals.get(local) else {
        return trap("record field assignment root out of range");
    };
    if !owner.mutable || f.params.contains(&local) || !matches!(owner.ty, Ty::Record { .. }) {
        return trap("record field assignment root must be mutable owned non-parameter");
    }
    let Some((_, terminal)) = owner.ty.record_field_path(path) else {
        return trap("record field assignment path invalid");
    };
    Ok(terminal)
}
fn record_array_parameter(f: &Function, id: usize) -> bool {
    f.params.contains(&id)
        && f.locals.get(id).is_some_and(|local|
            matches!(&local.ty, Ty::Array(elem, _) if matches!(elem.as_ref(), Ty::Record { .. })))
}
fn validate_record_array_store(f: &Function, local: usize, index: &Ty, value: &Ty) -> Result<()> {
    let owner = f
        .locals
        .get(local)
        .ok_or_else(|| Stop::Trap("record array assignment root out of range".into()))?;
    let Ty::Array(element, _) = &owner.ty else {
        return trap("record array assignment type mismatch");
    };
    if !owner.mutable || f.params.contains(&local) {
        return trap("record array assignment root must be mutable owned non-parameter");
    }
    if owner.ty.owned_record_array_layout().is_none()
        || element.as_ref() != value
        || !valid_index(index)
    {
        return trap("record array assignment type mismatch");
    }
    Ok(())
}
fn validate_owned_field_store(
    f: &Function,
    local: usize,
    path: &[usize],
    value: &Ty,
) -> Result<()> {
    if owned_field_terminal(f, local, path)? != value {
        return trap("record field assignment type mismatch");
    }
    Ok(())
}
fn validate_owned_field_index(
    f: &Function,
    local: usize,
    path: &[usize],
    index: &Ty,
    value: &Ty,
) -> Result<usize> {
    let terminal = owned_field_terminal(f, local, path)?;
    let Ty::Array(element, extent) = terminal else {
        return trap("record array field index type mismatch");
    };
    if !valid_index(index)
        || element.as_ref() != value
        || !valid_owned_array(terminal)
        || *extent > rable_mir::MAX_RECORD_ARRAY_ELEMENTS
    {
        return trap("record array field index type mismatch");
    }
    Ok(*extent)
}
/// Traverse immediate declaration indices, retaining the actual nested value
/// tree, rather than adding flattened word offsets or using host addresses.
fn record_path_mut<'a>(data: &'a mut Data, ty: &Ty, path: &[usize]) -> Result<&'a mut Data> {
    let Some((&index, rest)) = path.split_first() else {
        return Ok(data);
    };
    let Some((_, layout)) = record_fields(ty) else {
        return trap("record field assignment path invalid");
    };
    let Some((_, child_ty)) = layout.get(index) else {
        return trap("record field assignment path invalid");
    };
    let Data::Record { ty: stored, fields } = data else {
        return trap("record field owner value type mismatch");
    };
    if stored != ty || fields.len() != layout.len() {
        return trap("record field owner value type mismatch");
    }
    let child = fields
        .get_mut(index)
        .ok_or_else(|| Stop::Trap("record field assignment path invalid".into()))?;
    record_path_mut(child, child_ty, rest)
}
/// Replace exactly one declaration-order path in a validated, owned record
/// value. Every visited node has its declared nominal type; disjoint fields
/// and all independent snapshots remain unchanged. No flattened addresses,
/// pointers or mutable reference values participate in this operation.
fn replace_record_path(data: &mut Data, ty: &Ty, path: &[usize], value: Data) -> Result<()> {
    let Some((_, terminal)) = ty.record_field_path(path) else {
        return trap("record field assignment path invalid");
    };
    if !check_sort(&value, terminal, Mode::Machine) {
        return trap("record field assignment type mismatch");
    }
    *record_path_mut(data, ty, path)? = value;
    Ok(())
}

fn is_exclusive(ty: &Ty) -> bool {
    ty.borrowed_array().is_some_and(|(_, _, mutable)| mutable)
        || ty.borrowed_slice().is_some_and(|(_, mutable)| mutable)
}
fn slice_extent_error(mutable: bool) -> &'static str {
    if mutable {
        "exclusive slice borrow extent out of bounds"
    } else {
        "shared slice borrow extent out of bounds"
    }
}
fn slice_cap_error(mutable: bool) -> &'static str {
    if mutable {
        "exclusive slice length exceeds cap"
    } else {
        "shared slice length exceeds cap"
    }
}
fn slice_index_error(mutable: bool) -> &'static str {
    if mutable {
        "exclusive slice index out of bounds"
    } else {
        "shared slice index out of bounds"
    }
}
struct ProjectedSubslice {
    child: Data,
    start: usize,
    len: usize,
    parent_len: usize,
}

#[derive(Clone, Copy)]
enum CallWriteback {
    OwnerArray(usize),
    OwnerSlice {
        local: usize,
        start: usize,
        len: usize,
    },
    ParentSlice {
        local: usize,
        start: usize,
        len: usize,
        parent_len: usize,
    },
    Forwarded(usize),
}
fn validate_slice_borrow(
    f: &Function,
    reference: &Ty,
    local: usize,
    start: &Expr,
    len: &Expr,
) -> Result<usize> {
    let Some((element, mutable)) = reference.borrowed_slice() else {
        return trap("shared slice borrow type mismatch");
    };
    let Some(owner) = f.locals.get(local) else {
        return trap("unknown local");
    };
    let owner_error = if mutable {
        "exclusive slice borrow owner type mismatch"
    } else {
        "shared slice borrow owner type mismatch"
    };
    let Ty::Array(t, n) = &owner.ty else {
        return trap(owner_error);
    };
    if t.as_ref() != element
        || *n > 256
        || start.ty != Ty::U64
        || len.ty != Ty::U64
        || (mutable && !owner.mutable)
    {
        return trap(owner_error);
    }
    Ok(*n)
}
fn subslice_tag(mutable: bool) -> &'static str {
    if mutable {
        "exclusive subslice"
    } else {
        "shared subslice"
    }
}

fn validate_subslice(
    f: &Function,
    reference: &Ty,
    parent: usize,
    start: &Expr,
    len: &Expr,
    mutable: bool,
) -> Result<()> {
    let tag = subslice_tag(mutable);
    let Some((element, child_mutable)) = reference.borrowed_slice() else {
        return trap(&format!("{tag} child type mismatch"));
    };
    if child_mutable != mutable {
        return trap(&format!("{tag} child type mismatch"));
    }
    if !aggregate_scalar(element)
        || !f.params.contains(&parent)
        || f.locals
            .get(parent)
            .is_none_or(|p| p.mutable || &p.ty != reference)
    {
        let permission = if mutable { "exclusive" } else { "shared" };
        return trap(&format!(
            "{tag} parent must be an immutable {permission} slice parameter"
        ));
    }
    for endpoint in [start, len] {
        if endpoint.ty != Ty::U64 {
            return trap(&format!("{tag} endpoint must be u64"));
        }
        match endpoint.kind {
            E::Int(value) if (0..=u64::MAX as i128).contains(&value) => {}
            E::Local(id)
                if f.locals
                    .get(id)
                    .is_some_and(|l| !l.mutable && l.ty == Ty::U64) => {}
            _ => return trap(&format!("{tag} endpoint must be an immutable u64 capture")),
        }
    }
    Ok(())
}

/// Narrow must-initialization check for the immutable endpoint locals
/// required by subslice arguments. This is not a general borrow checker.
/// Each reachable join intersects facts from every predecessor; dead
/// blocks receive only parameters and assignments within that block.
fn validate_subslice_captures(f: &Function) -> Result<()> {
    fn endpoints(statement: &Statement) -> impl Iterator<Item = usize> + '_ {
        let args: &[Expr] = match statement {
            Statement::Call { args, .. } => args,
            _ => &[],
        };
        args.iter().flat_map(|arg| {
            let pair = match &arg.kind {
                E::BorrowSharedSubslice { start, len, .. }
                | E::BorrowExclusiveSubslice { start, len, .. } => {
                    [Some(start.as_ref()), Some(len.as_ref())]
                }
                _ => [None, None],
            };
            pair.into_iter()
                .flatten()
                .filter_map(|endpoint| match endpoint.kind {
                    E::Local(id) => Some(id),
                    _ => None,
                })
        })
    }

    fn destination(statement: &Statement) -> Option<usize> {
        match statement {
            Statement::Assign {
                place: Place::Local(id),
                ..
            }
            | Statement::Call { dest: id, .. } => Some(*id),
            _ => None,
        }
    }

    let captures: BTreeSet<_> = f
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .flat_map(endpoints)
        .collect();
    if captures.is_empty() {
        return Ok(());
    }
    const MAX_CAPTURE_FLOW_CELLS: usize = 1_000_000;
    if f.blocks
        .len()
        .checked_mul(captures.len())
        .is_none_or(|n| n > MAX_CAPTURE_FLOW_CELLS)
    {
        return Err(Stop::Limit);
    }
    if f.entry >= f.blocks.len() {
        return trap("invalid shared subslice capture graph entry");
    }
    let initial: BTreeSet<_> = f
        .params
        .iter()
        .copied()
        .filter(|p| captures.contains(p))
        .collect();
    let mut incoming = vec![None; f.blocks.len()];
    incoming[f.entry] = Some(initial.clone());
    let mut pending = VecDeque::from([f.entry]);

    while let Some(block_id) = pending.pop_front() {
        let block = &f.blocks[block_id];
        let mut out = incoming[block_id]
            .clone()
            .ok_or_else(|| Stop::Trap("missing shared subslice capture state".into()))?;
        for statement in &block.statements {
            if let Some(id) = destination(statement).filter(|id| captures.contains(id)) {
                out.insert(id);
            }
        }
        let targets = match block.terminator {
            Terminator::Goto(id) => [Some(id), None],
            Terminator::Branch {
                then_block,
                else_block,
                ..
            } => [Some(then_block), Some(else_block)],
            _ => [None, None],
        };
        for target in targets.into_iter().flatten() {
            let slot = incoming
                .get_mut(target)
                .ok_or_else(|| Stop::Trap("invalid shared subslice capture edge".into()))?;
            let merged: BTreeSet<_> = match slot {
                Some(previous) => previous.intersection(&out).copied().collect(),
                None => out.clone(),
            };
            if slot.as_ref() != Some(&merged) {
                *slot = Some(merged);
                pending.push_back(target);
            }
        }
    }

    for (block, state) in f.blocks.iter().zip(incoming) {
        let mut initialized = state.unwrap_or_else(|| initial.clone());
        for statement in &block.statements {
            for id in endpoints(statement) {
                if !initialized.contains(&id) {
                    return trap("shared subslice capture is not definitely initialized");
                }
            }
            if let Some(id) = destination(statement).filter(|id| captures.contains(id)) {
                initialized.insert(id);
            }
        }
    }
    Ok(())
}

fn validate_slice_index(result: &Ty, base: &Expr, index: &Expr) -> Result<()> {
    if !matches!(&base.ty, Ty::Slice(elem) if elem.as_ref() == result && aggregate_scalar(elem))
        || index.ty != Ty::U64
        || !matches!(base.kind, E::Deref(_))
    {
        return trap("shared slice index type mismatch");
    }
    Ok(())
}
fn validate_exclusive_store(f: &Function, local: usize, index: &Ty, value: &Ty) -> Result<()> {
    let Some(param) = f.locals.get(local) else {
        return trap("unknown local");
    };
    let valid = if let Some((element, _, mutable)) = param.ty.borrowed_array() {
        mutable && element == value && valid_index(index)
    } else if let Some((element, mutable)) = param.ty.borrowed_slice() {
        mutable && element == value && *index == Ty::U64
    } else {
        false
    };
    if !f.params.contains(&local) || param.mutable || !valid {
        return trap("exclusive reference store type mismatch");
    }
    Ok(())
}
/// A child reservation excludes even scalar reads through that parent in
/// later raw call actuals. Source captures may have materialized a scalar
/// before acquisition; a local value with no reference to the parent is
/// independent of the suspended capability.
fn validate_suspended_parents(
    arg: &Expr,
    suspended: &BTreeSet<usize>,
    remaining: &mut usize,
) -> Result<()> {
    if suspended.is_empty() {
        return Ok(());
    }
    let mut pending = vec![arg];
    while let Some(expr) = pending.pop() {
        *remaining = remaining.checked_sub(1).ok_or(Stop::Limit)?;
        let origin = match &expr.kind {
            E::Local(local) | E::Old(local) | E::Borrow { local, .. } => Some(*local),
            E::BorrowSlice { local, start, len } => {
                pending.extend([start.as_ref(), len.as_ref()]);
                Some(*local)
            }
            E::BorrowSharedSubslice { parent, start, len }
            | E::BorrowExclusiveSubslice { parent, start, len } => {
                pending.extend([start.as_ref(), len.as_ref()]);
                Some(*parent)
            }
            E::Binary(_, a, b) | E::Index(a, b) | E::ValueEq(a, b) => {
                pending.extend([a.as_ref(), b.as_ref()]);
                None
            }
            E::SliceIndex {
                base,
                start,
                len,
                index,
            } => {
                pending.extend([base.as_ref(), start.as_ref(), len.as_ref(), index.as_ref()]);
                None
            }
            E::Unary(_, child)
            | E::Cast(child)
            | E::Field(child, _)
            | E::SumTag(child)
            | E::SumField { base: child, .. }
            | E::Len(child)
            | E::Deref(child)
            | E::Fits { value: child, .. } => {
                pending.push(child.as_ref());
                None
            }
            E::Array(children)
            | E::Record(children)
            | E::SumVariant {
                fields: children, ..
            } => {
                pending.extend(children);
                None
            }
            E::Quantifier {
                lower, upper, body, ..
            } => {
                pending.extend([lower.as_ref(), upper.as_ref(), body.as_ref()]);
                None
            }
            E::Int(_) | E::Bool(_) | E::Unit | E::Result | E::EnumVariant(_) => None,
        };
        if origin.is_some_and(|id| suspended.contains(&id)) {
            return trap("exclusive subslice parent suspended during later call argument");
        }
    }
    Ok(())
}

/// Provenance is a whole owned local or a forwarded reference parameter.
/// Distinct formal parameters are independent except shared-only aliases.
fn validate_call_aliases(args: &[Expr]) -> Result<()> {
    let mut origins = BTreeMap::<usize, bool>::new();
    let mut suspended = BTreeSet::new();
    let mut remaining = 1_000_000;
    for arg in args {
        validate_suspended_parents(arg, &suspended, &mut remaining)?;
        let mutable = if let Some((_, _, mutable)) = arg.ty.borrowed_array() {
            mutable
        } else if let Some((_, mutable)) = arg.ty.borrowed_slice() {
            mutable
        } else {
            continue;
        };
        let local = match arg.kind {
            E::Borrow { mutable: m, local }
                if m == mutable && arg.ty.borrowed_array().is_some() =>
            {
                local
            }
            E::BorrowSlice { local, .. } if arg.ty.borrowed_slice().is_some() => local,
            E::BorrowSharedSubslice { parent, .. }
                if !mutable && arg.ty.shared_slice().is_some() =>
            {
                parent
            }
            E::BorrowExclusiveSubslice { parent, .. }
                if mutable && arg.ty.borrowed_slice().is_some() =>
            {
                parent
            }
            E::Local(local) => local,
            _ => return trap("invalid reference call provenance"),
        };
        if origins
            .insert(local, mutable)
            .is_some_and(|old| old || mutable)
        {
            return trap("exclusive reference call argument aliases");
        }
        if let E::BorrowExclusiveSubslice { parent, .. } = arg.kind {
            suspended.insert(parent);
        }
    }
    Ok(())
}
fn immutable_parameters(f: &Function) -> Result<()> {
    let ids = f.params.iter().copied().collect::<BTreeSet<_>>();
    if ids.len() != f.params.len() {
        return trap("duplicate callee parameter");
    }
    for st in f.blocks.iter().flat_map(|b| &b.statements) {
        let write = match st {
            Statement::Assign {
                place:
                    Place::Local(id)
                    | Place::Index { local: id, .. }
                    | Place::Field { local: id, .. }
                    | Place::FieldIndex { local: id, .. },
                ..
            }
            | Statement::Call { dest: id, .. } => Some(*id),
            _ => None,
        };
        if write.is_some_and(|id| ids.contains(&id)) {
            return trap("assignment to callee parameter");
        }
    }
    Ok(())
}
/// Aggregate results always use the internal fixed-value ABI, including when
/// an isolated helper is executed as a replay witness. The hidden output word
/// is counted for every aggregate, even a zero-length array.
fn validate_aggregate_result(f: &Function) -> Result<()> {
    if matches!(&f.ret, Ty::Enum { .. }) && f.name == "main" {
        return trap("enum main return unsupported");
    }
    if !aggregate_result(&f.ret) {
        if call_scalar(&f.ret) || f.ret == Ty::Unit {
            return Ok(());
        }
        return trap("unsupported function result");
    }
    if f.name == "main" {
        return trap("aggregate main return unsupported");
    }
    if !f.total {
        return trap("aggregate-return helper must be total");
    }
    if !called_result(&f.ret) {
        return trap("unsupported aggregate return type");
    }
    if f.params.len() > MAX_LOGICAL_PARAMS {
        return trap("callee logical parameter limit exceeded");
    }
    let mut words = 1usize;
    for id in &f.params {
        let Some(param) = f.locals.get(*id) else {
            return trap("invalid callee parameter");
        };
        if param.mutable {
            return trap("callee parameter must be immutable");
        }
        let Some(n) = argument_words(&param.ty) else {
            return trap("unsupported call parameter ABI");
        };
        words += n;
        if words > MAX_CALL_WORDS {
            return trap("call ABI word limit exceeded");
        }
    }
    immutable_parameters(f)
}
fn validate_reference_parameters(f: &Function) -> Result<()> {
    let mut has_ref = false;
    for (id, local) in f.locals.iter().enumerate() {
        if matches!(&local.ty, Ty::Ref { .. }) {
            has_ref = true;
            if !valid_ref(&local.ty) {
                return trap("unsupported shared reference shape");
            }
            if !f.params.contains(&id) || local.mutable {
                return trap("shared references must be immutable parameters");
            }
        }
    }
    if !has_ref {
        return Ok(());
    }
    if f.name == "main" || !f.total {
        return trap("shared reference helper must be total and non-main");
    }
    if f.params.len() > MAX_LOGICAL_PARAMS {
        return trap("callee logical parameter limit exceeded");
    }
    let mut words = usize::from(aggregate_result(&f.ret));
    for id in &f.params {
        let Some(param) = f.locals.get(*id) else {
            return trap("invalid callee parameter");
        };
        if param.mutable {
            return trap("callee parameter must be immutable");
        }
        let Some(n) = argument_words(&param.ty) else {
            return trap("unsupported call parameter ABI");
        };
        words += n;
        if words > MAX_CALL_WORDS {
            return trap("call ABI word limit exceeded");
        }
    }
    immutable_parameters(f)
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum RefContext {
    Ordinary,
    CallArgument,
    DerefOperand,
    SliceBase,
}
/// Only a direct immutable param expression, old(param) under a logical
/// dereference, or a fresh call-only borrow may carry a reference type.
fn validate_reference_expr(f: &Function, e: &Expr, mode: Mode, context: RefContext) -> Result<()> {
    if let E::BorrowExclusiveSubslice { parent, start, len } = &e.kind {
        if context != RefContext::CallArgument || mode != Mode::Machine {
            return trap("exclusive subslice outside executable direct call");
        }
        return validate_subslice(f, &e.ty, *parent, start, len, true);
    }
    if let E::BorrowSharedSubslice { parent, start, len } = &e.kind {
        if context != RefContext::CallArgument || mode != Mode::Machine {
            return trap("shared subslice outside executable direct call");
        }
        return validate_subslice(f, &e.ty, *parent, start, len, false);
    }
    if matches!(&e.ty, Ty::Slice(_)) {
        if context != RefContext::SliceBase || !matches!(e.kind, E::Deref(_)) {
            return trap("unsized shared slice value escapes index or length");
        }
        return Ok(());
    }
    if !matches!(&e.ty, Ty::Ref { .. }) {
        return Ok(());
    }
    if !valid_ref(&e.ty) {
        return trap("unsupported shared reference shape");
    }
    match (&e.kind, context, mode) {
        (E::Borrow { .. } | E::BorrowSlice { .. }, RefContext::CallArgument, Mode::Machine) => {
            Ok(())
        }
        (E::Local(id), RefContext::CallArgument, Mode::Machine)
        | (E::Local(id), RefContext::DerefOperand, _)
        | (E::Old(id), RefContext::DerefOperand, Mode::Spec) => {
            if !f.params.contains(id) || f.locals.get(*id).is_none_or(|l| l.ty != e.ty || l.mutable)
            {
                return trap("invalid shared reference parameter");
            }
            Ok(())
        }
        _ => trap("shared reference value escapes permitted use"),
    }
}
/// Keep the same nominal declaration shape for every name throughout
/// direct MIR. Recursively register each nested record and direct sum
/// declaration rather than considering only its enclosing aggregate. All previously stored
/// trees have passed the shared finite-depth/word layout check, so exact
/// structural equality is bounded as well.
struct NominalRegistry<'a> {
    types: BTreeMap<&'a str, &'a Ty>,
    record_count: usize,
    remaining: usize,
}
impl<'a> NominalRegistry<'a> {
    fn new() -> Self {
        Self {
            types: BTreeMap::new(),
            record_count: 0,
            remaining: 4_000_000,
        }
    }
    fn charge(&mut self) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| Stop::Trap("nominal annotation budget exceeded".into()))?;
        Ok(())
    }

    fn register(&mut self, ty: &'a Ty) -> Result<()> {
        let expanded = matches!(ty, Ty::Sum { variants, .. } if variants.iter().any(|(_, fields)|
            fields.iter().any(|child| matches!(child, Ty::Sum { .. }))));
        if expanded {
            // Validate the shared per-tree depth, metadata and word bounds
            // before walking the full type. Count every declared type node
            // against the existing whole-program annotation budget, including
            // inactive variants and zero-length arrays. This extra expanded
            // charge is confined to the new direct nested-sum profile.
            if sum_layout(ty).is_none() {
                return trap("invalid sum layout");
            }
            let mut work = vec![ty];
            while let Some(node) = work.pop() {
                self.charge()?;
                match node {
                    Ty::Sum { variants, .. } => {
                        work.extend(variants.iter().flat_map(|(_, fields)| fields));
                    }
                    Ty::Record { fields, .. } => work.extend(fields.iter().map(|(_, ty)| ty)),
                    Ty::Array(element, _) => work.push(element.as_ref()),
                    _ => (),
                }
            }
        }
        self.register_inner(ty, !expanded)
    }

    /// In an expanded nested sum, child nodes have already been charged for
    /// this annotation; register their identities without charging twice.
    /// Existing nonnested annotations retain their former accounting.
    fn register_inner(&mut self, ty: &'a Ty, charge: bool) -> Result<()> {
        if charge {
            self.charge()?;
        }
        let name = match ty {
            Ty::Record { .. } => {
                record_fields(ty)
                    .ok_or_else(|| Stop::Trap("invalid record layout".into()))?
                    .0
            }
            Ty::Array(element, _) if matches!(element.as_ref(), Ty::Record { .. }) => {
                if ty.owned_record_array_layout().is_none() {
                    return trap("invalid owned record array layout");
                }
                return self.register_inner(element, charge);
            }
            Ty::Enum { .. } => {
                enum_variants(ty)
                    .ok_or_else(|| Stop::Trap("invalid enum layout".into()))?
                    .0
            }
            Ty::Sum { .. } => {
                sum_layout(ty)
                    .ok_or_else(|| Stop::Trap("invalid sum layout".into()))?
                    .0
            }
            _ if !matches!(ty, Ty::Ref { .. } | Ty::Slice(_)) && contains_slice(ty) => {
                return trap("nested unsized slices unsupported");
            }
            _ if contains_record(ty) => return trap("nested arrays of records unsupported"),
            _ if contains_enum(ty) => return trap("nested enums unsupported"),
            _ if !matches!(ty, Ty::Ref { .. }) && contains_ref(ty) => {
                return trap("nested references unsupported");
            }
            Ty::Array(..) if !valid_owned_array(ty) => {
                return trap("unsupported owned array element type");
            }
            _ => return Ok(()),
        };
        if let Some(old) = self.types.get(name) {
            if *old != ty {
                return trap(if matches!(ty, Ty::Sum { .. }) {
                    "inconsistent nominal sum layout"
                } else if matches!(ty, Ty::Enum { .. }) {
                    "inconsistent nominal enum layout"
                } else {
                    "inconsistent nominal record layout"
                });
            }
            // An identical already validated declaration has already
            // registered its nested child identities.
            return Ok(());
        }
        self.types.insert(name, ty);
        if let Ty::Record { fields, .. } = ty {
            self.record_count += 1;
            if self.record_count > 1024 {
                return trap("record declaration limit exceeded");
            }
            for (_, child) in fields {
                if contains_record(child) {
                    self.register_inner(child, charge)?;
                }
            }
        } else if let Ty::Sum { variants, .. } = ty {
            // Nominal declaration identity is a whole-program property,
            // not conditional on the variant reached during execution.
            for (_, fields) in variants {
                for child in fields {
                    if matches!(child, Ty::Sum { .. }) || contains_record(child) {
                        self.register_inner(child, charge)?;
                    }
                }
            }
        }
        Ok(())
    }
}
fn scan_nominal_annotations<'a>(f: &'a Function, records: &mut NominalRegistry<'a>) -> Result<()> {
    let mut work = f
        .requires
        .iter()
        .chain(&f.ensures)
        .map(|expr| (expr, Mode::Spec, RefContext::Ordinary))
        .collect::<Vec<_>>();
    for block in &f.blocks {
        work.extend(
            block
                .invariants
                .iter()
                .map(|e| (e, Mode::Spec, RefContext::Ordinary)),
        );
        work.extend(
            block
                .decreases
                .iter()
                .map(|e| (e, Mode::Spec, RefContext::Ordinary)),
        );
        for s in &block.statements {
            match s {
                Statement::Call { dest, args, .. } => {
                    if record_array_parameter(f, *dest) {
                        return trap("record array parameter cannot be assigned");
                    }
                    work.extend(
                        args.iter()
                            .map(|e| (e, Mode::Machine, RefContext::CallArgument)),
                    );
                }
                Statement::Assign { place, value } => {
                    if let Place::Local(local) = place {
                        if record_array_parameter(f, *local) {
                            return trap("record array parameter cannot be assigned");
                        }
                        let dest = f.locals.get(*local);
                        if (contains_record(&value.ty)
                            || dest.is_some_and(|l| contains_record(&l.ty)))
                            && dest.is_none_or(|l| l.ty != value.ty)
                        {
                            return trap("assignment type mismatch");
                        }
                    }
                    if let Place::Index { local, index } = place
                        && (contains_record(&value.ty)
                            || f.locals.get(*local).is_some_and(|l| contains_record(&l.ty)))
                    {
                        validate_record_array_store(f, *local, &index.ty, &value.ty)?;
                    }
                    if let Place::DerefIndex { local, index } = place {
                        validate_exclusive_store(f, *local, &index.ty, &value.ty)?;
                    }
                    if let Place::Field { local, path } = place {
                        validate_owned_field_store(f, *local, path, &value.ty)?;
                    }
                    if let Place::FieldIndex { local, path, index } = place {
                        validate_owned_field_index(f, *local, path, &index.ty, &value.ty)?;
                    }
                    work.push((value, Mode::Machine, RefContext::Ordinary));
                    if let Place::Index { index, .. }
                    | Place::DerefIndex { index, .. }
                    | Place::FieldIndex { index, .. } = place
                    {
                        work.push((index, Mode::Machine, RefContext::Ordinary));
                    }
                }
                Statement::Check { predicate, .. } => {
                    work.push((predicate, Mode::Spec, RefContext::Ordinary))
                }
            }
        }
        match &block.terminator {
            Terminator::Branch { condition, .. } => {
                work.push((condition, Mode::Machine, RefContext::Ordinary))
            }
            Terminator::Return(expr) => work.push((expr, Mode::Machine, RefContext::Ordinary)),
            _ => {}
        }
    }
    while let Some((expr, mode, context)) = work.pop() {
        records.register(&expr.ty)?;
        validate_reference_expr(f, expr, mode, context)?;
        match &expr.kind {
            E::Local(id) | E::Old(id)
                if f.locals
                    .get(*id)
                    .is_some_and(|l| contains_ref(&l.ty) && l.ty != expr.ty) =>
            {
                return trap("reference parameter cannot be retyped");
            }
            E::Local(id) | E::Old(id)
                if (contains_record(&expr.ty)
                    || f.locals.get(*id).is_some_and(|l| contains_record(&l.ty)))
                    && f.locals.get(*id).is_none_or(|l| l.ty != expr.ty) =>
            {
                return trap("record local type mismatch");
            }
            E::Local(id) | E::Old(id)
                if (matches!(expr.ty, Ty::Array(..))
                    || f.locals
                        .get(*id)
                        .is_some_and(|l| matches!(l.ty, Ty::Array(..))))
                    && f.locals.get(*id).is_none_or(|l| l.ty != expr.ty) =>
            {
                return trap("local type mismatch");
            }
            E::Result
                if (contains_record(&expr.ty)
                    || contains_record(&f.ret)
                    || matches!(expr.ty, Ty::Array(..))
                    || matches!(f.ret, Ty::Array(..)))
                    && (expr.ty != f.ret || mode != Mode::Spec) =>
            {
                return trap("invalid result expression");
            }
            E::Local(id) | E::Old(id) if f.locals.get(*id).is_none_or(|l| l.ty != expr.ty) => {
                return trap("local type mismatch");
            }
            E::Result if expr.ty != f.ret || mode != Mode::Spec => {
                return trap("invalid result expression");
            }
            E::EnumVariant(tag) => {
                let Some((_, variants)) = enum_variants(&expr.ty) else {
                    return trap("invalid enum constructor type");
                };
                if *tag >= variants.len() {
                    return trap("enum variant out of range");
                }
            }
            E::SumVariant { variant, fields } => {
                let layout = sum_payload_types(&expr.ty, *variant)?;
                if fields.len() != layout.len()
                    || fields.iter().zip(layout).any(|(x, ty)| &x.ty != ty)
                {
                    return trap("sum constructor payload type mismatch");
                }
                work.extend(fields.iter().map(|e| (e, mode, RefContext::Ordinary)));
            }
            E::SumTag(base) => {
                if expr.ty != Ty::U64 || sum_layout(&base.ty).is_none() {
                    return trap("invalid sum tag projection");
                }
                work.push((base.as_ref(), mode, RefContext::Ordinary));
            }
            E::SumField {
                base,
                variant,
                field,
            } => {
                let layout = sum_payload_types(&base.ty, *variant)?;
                let Some(field_ty) = layout.get(*field) else {
                    return trap("sum payload field index out of range");
                };
                if field_ty != &expr.ty {
                    return trap("sum payload field type mismatch");
                }
                work.push((base.as_ref(), mode, RefContext::Ordinary));
            }
            E::SliceIndex {
                base,
                start,
                len,
                index,
            } => {
                if mode != Mode::Spec {
                    return trap("logical slice index outside specification");
                }
                slice_backing_length(&expr.ty, base, start, len, index)?;
                work.extend(
                    [base.as_ref(), start.as_ref(), len.as_ref(), index.as_ref()]
                        .map(|e| (e, mode, RefContext::Ordinary)),
                );
            }
            E::ValueEq(a, b) => {
                if mode != Mode::Spec
                    || expr.ty != Ty::Bool
                    || a.ty != b.ty
                    || !a.ty.proof_value_equality()
                {
                    return trap(
                        "owned value equality requires exact same admitted type in a specification",
                    );
                }
                work.push((a.as_ref(), mode, RefContext::Ordinary));
                work.push((b.as_ref(), mode, RefContext::Ordinary));
            }
            E::Binary(op, a, b) => {
                if matches!(op, B::BitAnd | B::BitOr | B::BitXor | B::Shl | B::Shr) {
                    bitwise_shape(*op, &expr.ty, &a.ty, &b.ty)?;
                }
                if matches!(op, B::Eq | B::Ne)
                    && (contains_record(&a.ty)
                        || contains_record(&b.ty)
                        || aggregate_sum(&a.ty)
                        || aggregate_sum(&b.ty))
                {
                    return trap("equality type mismatch");
                }
                work.push((a.as_ref(), mode, RefContext::Ordinary));
                work.push((b.as_ref(), mode, RefContext::Ordinary));
            }
            E::Index(a, b) => {
                let usage = if matches!(a.ty, Ty::Slice(_)) {
                    validate_slice_index(&expr.ty, a, b)?;
                    RefContext::SliceBase
                } else {
                    if !valid_index(&b.ty)
                        || !matches!(&a.ty, Ty::Array(elem,_) if elem.as_ref()==&expr.ty)
                    {
                        return trap("index expression type mismatch");
                    }
                    RefContext::Ordinary
                };
                work.push((a.as_ref(), mode, usage));
                work.push((b.as_ref(), mode, RefContext::Ordinary));
            }
            E::BorrowExclusiveSubslice { parent, start, len } => {
                if context != RefContext::CallArgument || mode != Mode::Machine {
                    return trap("exclusive subslice outside executable direct call");
                }
                validate_subslice(f, &expr.ty, *parent, start, len, true)?;
                work.push((start.as_ref(), mode, RefContext::Ordinary));
                work.push((len.as_ref(), mode, RefContext::Ordinary));
            }
            E::BorrowSharedSubslice { parent, start, len } => {
                if context != RefContext::CallArgument || mode != Mode::Machine {
                    return trap("shared subslice outside executable direct call");
                }
                validate_subslice(f, &expr.ty, *parent, start, len, false)?;
                work.push((start.as_ref(), mode, RefContext::Ordinary));
                work.push((len.as_ref(), mode, RefContext::Ordinary));
            }
            E::BorrowSlice { local, start, len } => {
                if context != RefContext::CallArgument || mode != Mode::Machine {
                    return trap("shared slice borrow outside executable call");
                }
                validate_slice_borrow(f, &expr.ty, *local, start, len)?;
                work.push((start.as_ref(), mode, RefContext::Ordinary));
                work.push((len.as_ref(), mode, RefContext::Ordinary));
            }
            E::Borrow { mutable, local } => {
                if context != RefContext::CallArgument
                    || mode != Mode::Machine
                    || expr
                        .ty
                        .borrowed_array()
                        .is_none_or(|(_, _, m)| m != *mutable)
                    || f.locals.get(*local).is_none_or(|l| {
                        Some(&l.ty) != borrowed_inner(&expr.ty) || (*mutable && !l.mutable)
                    })
                {
                    return trap("invalid shared array borrow");
                }
            }
            E::Deref(base) => {
                if borrowed_inner(&base.ty) != Some(&expr.ty) {
                    return trap("shared array dereference type mismatch");
                }
                work.push((base.as_ref(), mode, RefContext::DerefOperand));
            }
            E::Len(a) => {
                let usage = if matches!(a.ty, Ty::Slice(_)) {
                    if expr.ty != Ty::U64 {
                        return trap("shared slice length type mismatch");
                    }
                    RefContext::SliceBase
                } else {
                    if expr.ty != Ty::U64 || !matches!(a.ty, Ty::Array(..)) {
                        return trap("length of non-array");
                    }
                    RefContext::Ordinary
                };
                work.push((a.as_ref(), mode, usage));
            }
            E::Field(base, index) => {
                let Some((_, layout)) = record_fields(&base.ty) else {
                    return trap("invalid record projection");
                };
                let Some((_, field_ty)) = layout.get(*index) else {
                    return trap("record field index out of range");
                };
                if field_ty != &expr.ty {
                    return trap("record field type mismatch");
                }
                work.push((base.as_ref(), mode, RefContext::Ordinary));
            }
            E::Record(xs) => {
                let Some((_, layout)) = record_fields(&expr.ty) else {
                    return trap("invalid record layout");
                };
                if xs.len() != layout.len() || xs.iter().zip(layout).any(|(x, (_, ty))| &x.ty != ty)
                {
                    return trap("record field type mismatch");
                }
                work.extend(xs.iter().map(|e| (e, mode, RefContext::Ordinary)));
            }
            E::Unary(op, a) => {
                if *op == UnOp::BitNot && (!numeric(&a.ty) || expr.ty != a.ty) {
                    return trap("bitwise operand type mismatch");
                }
                work.push((a.as_ref(), mode, RefContext::Ordinary));
            }
            E::Cast(a) => work.push((a.as_ref(), mode, RefContext::Ordinary)),
            E::Array(xs) => {
                let Ty::Array(elem, n) = &expr.ty else {
                    return trap("array expression type mismatch");
                };
                if !valid_owned_array(&expr.ty)
                    || *n != xs.len()
                    || xs.iter().any(|x| &x.ty != elem.as_ref())
                {
                    return trap("expression type mismatch");
                }
                work.extend(xs.iter().map(|e| (e, mode, RefContext::Ordinary)));
            }
            E::Quantifier {
                lower, upper, body, ..
            } => {
                work.push((lower.as_ref(), mode, RefContext::Ordinary));
                work.push((upper.as_ref(), mode, RefContext::Ordinary));
                work.push((body.as_ref(), mode, RefContext::Ordinary));
            }
            E::Fits { ty, value } => {
                if contains_slice(ty) {
                    return trap("unsized shared slice value escapes index or length");
                }
                records.register(ty)?;
                work.push((value.as_ref(), mode, RefContext::Ordinary));
            }
            _ => {}
        }
    }
    Ok(())
}
/// Validate graph structure independent of which path execution takes.
/// Topological removal is iterative so hostile recursion cannot consume
/// the Rust call stack. Verify signature and parameter immutability for
/// every actual callee, preserving standalone invocation of array fixtures.
fn call_graph(program: &Program) -> Result<Functions<'_>> {
    let mut names = Functions::new();
    let mut nominal_types = NominalRegistry::new();
    for f in &program.functions {
        validate_aggregate_result(f)?;
        if f.params
            .iter()
            .any(|&id| f.locals.get(id).is_some_and(|l| l.ty == Ty::Unit))
        {
            return trap("unit parameter ABI is unsupported");
        }
        nominal_types.register(&f.ret)?;
        for (id, local) in f.locals.iter().enumerate() {
            if matches!(&local.ty, Ty::Array(elem, _) if matches!(elem.as_ref(), Ty::Record { .. }))
                && f.params.contains(&id)
                && local.mutable
            {
                return trap("record array parameter must be immutable");
            }
            if matches!(local.ty, Ty::Slice(_)) {
                return trap("unsized shared slice local unsupported");
            }
            nominal_types.register(&local.ty)?;
        }
        validate_reference_parameters(f)?;
        scan_nominal_annotations(f, &mut nominal_types)?;
        validate_subslice_captures(f)?;
        if names.insert(&f.name, f).is_some() {
            return trap("duplicate function name");
        }
    }
    if nominal_types.types.keys().any(|n| names.contains_key(n)) {
        return trap("nominal type conflicts with function name");
    }
    let mut incoming = names
        .keys()
        .map(|n| (*n, 0usize))
        .collect::<BTreeMap<_, _>>();
    let mut outgoing = BTreeMap::<&str, Vec<&str>>::new();
    let mut checked_callees = BTreeSet::new();
    for f in &program.functions {
        for s in f.blocks.iter().flat_map(|b| &b.statements) {
            if let Statement::Call {
                function,
                dest,
                args,
            } = s
            {
                let Some(&callee) = names.get(function.as_str()) else {
                    return trap("unknown callee");
                };
                if function == "main" || !callee.total || !called_result(&callee.ret) {
                    return trap("unsupported callee");
                }
                if callee.params.len() != args.len() {
                    return trap("call argument count mismatch");
                }
                if f.locals.get(*dest).is_none_or(|d| d.ty != callee.ret) {
                    return trap("call destination type mismatch");
                }
                if callee.params.len() > MAX_LOGICAL_PARAMS {
                    return trap("callee logical parameter limit exceeded");
                }
                let mut words = usize::from(aggregate_result(&callee.ret));
                for (id, arg) in callee.params.iter().zip(args) {
                    let Some(param) = callee.locals.get(*id) else {
                        return trap("invalid callee parameter");
                    };
                    if param.ty != arg.ty {
                        return trap("call argument type mismatch");
                    }
                    if param.mutable {
                        return trap("callee parameter must be immutable");
                    }
                    let Some(n) = argument_words(&param.ty) else {
                        return trap("unsupported call parameter ABI");
                    };
                    words += n;
                    if words > MAX_CALL_WORDS {
                        return trap("call ABI word limit exceeded");
                    }
                }
                validate_call_aliases(args)?;
                if checked_callees.insert(function.as_str()) {
                    immutable_parameters(callee)?;
                }
                let callee_name = callee.name.as_str();
                *incoming
                    .get_mut(callee_name)
                    .ok_or_else(|| Stop::Trap("unknown callee".into()))? += 1;
                outgoing
                    .entry(f.name.as_str())
                    .or_default()
                    .push(callee_name);
            }
        }
    }
    let mut queue = incoming
        .iter()
        .filter(|(_, count)| **count == 0)
        .map(|(&n, _)| n)
        .collect::<VecDeque<_>>();
    let mut visited = 0;
    while let Some(n) = queue.pop_front() {
        visited += 1;
        for &dest in outgoing.get(n).into_iter().flatten() {
            let count = incoming
                .get_mut(dest)
                .ok_or_else(|| Stop::Trap("unknown callee".into()))?;
            *count -= 1;
            if *count == 0 {
                queue.push_back(dest);
            }
        }
    }
    if visited != names.len() {
        return trap("recursive call graph");
    }
    Ok(names)
}
pub(crate) fn execute(program: &Program, entry: &str, args: &[Value], fuel: u64) -> Result<Value> {
    execute_metered(program, entry, args, fuel).map(|(value, _)| value)
}

/// The exact same interpreter and fuel counter; metering grants no new
/// execution or proof authority and reports consumption only on success.
pub(crate) fn execute_metered(
    program: &Program,
    entry: &str,
    args: &[Value],
    mut fuel: u64,
) -> Result<(Value, u64)> {
    let initial = fuel;
    let names = call_graph(program)?;
    let f = names
        .get(entry)
        .ok_or_else(|| Stop::Trap(format!("no function named {entry}")))?;
    let value = invoke(&names, f, args, &mut fuel, 1)?.value;
    Ok((value, initial.checked_sub(fuel).ok_or(Stop::Limit)?))
}
/// Successful return and exclusive parameter post-state, in declaration order.
/// On trap/limit no return is observed; this is not a rollback guarantee.
struct Invocation {
    value: Value,
    exclusive: Vec<(usize, Value)>,
    activation: Option<usize>,
}
// Opt-in independent scalar trace. The normal interpreter passes None and
// keeps its original semantics and fuel count. No machine metadata enters.
use rable_x86_model::{O0CallEvent, O0CallSiteId, O0LoopEdgeKind, O0LoopEvent};
struct ScalarTrace<'p> {
    ids: BTreeMap<&'p str, usize>,
    next: usize,
    events: Vec<O0CallEvent>,
    loop_events: Option<Vec<O0LoopEvent>>,
    copy_events: Option<Vec<crate::CopySourceEvent>>,
}
fn scalar_word(v: &Value) -> Result<u64> {
    match v {
        Value::U64(v) => Ok(*v),
        Value::U8(v) => Ok(u64::from(*v)),
        Value::U16(v) => Ok(u64::from(*v)),
        Value::U32(v) => Ok(u64::from(*v)),
        Value::I8(v) => Ok(*v as u64),
        Value::I16(v) => Ok(*v as u64),
        Value::I32(v) => Ok(*v as u64),
        Value::I64(v) => Ok(*v as u64),
        Value::Bool(v) => Ok(u64::from(*v)),
        _ => trap("O0 trace noncanonical scalar value"),
    }
}
impl ScalarTrace<'_> {
    fn emit(&mut self, event: O0CallEvent) -> Result<()> {
        if self.events.len() >= 12_288 {
            return Err(Stop::Limit);
        }
        self.events.push(event);
        Ok(())
    }
    fn id(&self, f: &Function) -> Result<usize> {
        self.ids
            .get(f.name.as_str())
            .copied()
            .ok_or_else(|| Stop::Trap("O0 trace function not in original MIR".into()))
    }
}
pub(crate) fn execute_closed_o0_calls(
    program: &Program,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>)> {
    execute_o0_call_trace(program, "main", fuel, false, 6)
}
pub(crate) fn execute_selected_o0_calls(
    program: &Program,
    entry: &str,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>)> {
    execute_o0_call_trace(program, entry, fuel, false, 6)
}
pub(crate) fn execute_closed_o0_wide_calls(
    program: &Program,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>)> {
    execute_o0_call_trace(program, "main", fuel, true, 6)
}
pub(crate) fn execute_closed_o0_stack32_calls(
    program: &Program,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>)> {
    execute_o0_call_trace(program, "main", fuel, true, 32)
}
pub(crate) fn execute_selected_o0_wide_calls(
    program: &Program,
    entry: &str,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>)> {
    execute_o0_call_trace(program, entry, fuel, true, 6)
}
pub(crate) fn execute_selected_o0_stack8_calls(
    program: &Program,
    entry: &str,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>)> {
    execute_o0_call_trace(program, entry, fuel, true, 8)
}
pub(crate) fn execute_selected_o0_stack32_calls(
    program: &Program,
    entry: &str,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>)> {
    execute_o0_call_trace(program, entry, fuel, true, 32)
}
fn execute_o0_call_trace(
    program: &Program,
    entry: &str,
    mut fuel: u64,
    wide: bool,
    limit: usize,
) -> Result<(Value, Vec<O0CallEvent>)> {
    if !matches!(limit, 6 | 8 | 32) {
        return Err(Stop::Limit);
    }
    if !(2..=16).contains(&program.functions.len()) || fuel > 1_000_000 {
        return Err(Stop::Limit);
    }
    let names = call_graph(program)?;
    let f = names
        .get(entry)
        .ok_or_else(|| Stop::Trap("O0 trace root absent".into()))?;
    let scalar = |t: &Ty| matches!(t, Ty::U64 | Ty::Bool) || wide && t.is_integer();
    for g in &program.functions {
        if g.params.len() > limit || !scalar(&g.ret) || g.locals.iter().any(|l| !scalar(&l.ty)) {
            return trap("O0 trace source scalar subset differs");
        }
    }
    let mut trace = Some(ScalarTrace {
        ids: program
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect(),
        next: 0,
        events: vec![],
        loop_events: None,
        copy_events: None,
    });
    let value = invoke_traced(&names, f, &[], &mut fuel, 1, &mut trace, None)?.value;
    Ok((value, trace.unwrap().events))
}
// Separate opt-in root CFG trace. Uses the same interpreter and fuel, and
// reports no trace for a trapped or incomplete invocation.
fn loop_word(v: &Value) -> Result<u64> {
    Ok(match v {
        Value::I8(v) => *v as u64,
        Value::I16(v) => *v as u64,
        Value::I32(v) => *v as u64,
        Value::I64(v) => *v as u64,
        Value::U8(v) => u64::from(*v),
        Value::U16(v) => u64::from(*v),
        Value::U32(v) => u64::from(*v),
        Value::U64(v) => *v,
        Value::Bool(v) => u64::from(*v),
        _ => return trap("O0 loop non-scalar return"),
    })
}
fn loop_event(trace: &mut Option<ScalarTrace<'_>>, e: O0LoopEvent) -> Result<()> {
    if let Some(events) = trace.as_mut().and_then(|t| t.loop_events.as_mut()) {
        if events.len() >= 200_000 {
            return Err(Stop::Limit);
        }
        events.push(e);
    }
    Ok(())
}
fn copy_slots(frame: &Frame<'_, '_>) -> Result<Vec<Option<Value>>> {
    frame
        .slots
        .iter()
        .zip(&frame.f.locals)
        .map(|(data, local)| {
            data.as_ref()
                .map(|value| value.clone().export(&local.ty))
                .transpose()
        })
        .collect()
}
fn copy_snapshot(
    trace: &Option<ScalarTrace<'_>>,
    frame: &Frame<'_, '_>,
) -> Result<Option<Vec<Option<Value>>>> {
    if trace.as_ref().is_some_and(|t| t.copy_events.is_some()) {
        Ok(Some(copy_slots(frame)?))
    } else {
        Ok(None)
    }
}
fn copy_record(trace: &mut Option<ScalarTrace<'_>>, event: crate::CopySourceEvent) -> Result<()> {
    if let Some(events) = trace.as_mut().and_then(|t| t.copy_events.as_mut()) {
        if events.len() >= 16_384 {
            return Err(Stop::Limit);
        }
        events.push(event);
    }
    Ok(())
}
pub(crate) fn execute_closed_o0_copy(
    program: &Program,
    mut fuel: u64,
) -> Result<(Value, Vec<crate::CopySourceEvent>)> {
    let [f] = program.functions.as_slice() else {
        return trap("Copy trace single main required");
    };
    if fuel > 100_000 || f.locals.len() > 256 || f.blocks.len() > 256 {
        return Err(Stop::Limit);
    }
    if f.name != "main"
        || !f.params.is_empty()
        || f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s, Statement::Call { .. }))
    {
        return trap("Copy trace unsupported source root");
    }
    let names = call_graph(program)?;
    let mut trace = Some(ScalarTrace {
        ids: BTreeMap::new(),
        next: 0,
        events: vec![],
        loop_events: None,
        copy_events: Some(vec![]),
    });
    let value = invoke_traced(&names, f, &[], &mut fuel, 1, &mut trace, None)?.value;
    Ok((value, trace.and_then(|t| t.copy_events).ok_or(Stop::Limit)?))
}

pub(crate) fn execute_closed_o0_loop(
    program: &Program,
    mut fuel: u64,
) -> Result<(Value, Vec<O0LoopEvent>)> {
    let [f] = program.functions.as_slice() else {
        return trap("O0 loop single main required");
    };
    if fuel > 1_000_000 {
        return Err(Stop::Limit);
    }
    if f.name != "main"
        || !f.params.is_empty()
        || f.locals
            .iter()
            .any(|l| !l.ty.is_integer() && l.ty != Ty::Bool)
        || !f.ret.is_integer() && f.ret != Ty::Bool
    {
        return trap("O0 loop scalar source profile differs");
    }
    let names = call_graph(program)?;
    let mut trace = Some(ScalarTrace {
        ids: BTreeMap::new(),
        next: 0,
        events: vec![],
        loop_events: Some(vec![]),
        copy_events: None,
    });
    let value = invoke_traced(&names, f, &[], &mut fuel, 1, &mut trace, None)?.value;
    Ok((value, trace.and_then(|t| t.loop_events).ok_or(Stop::Limit)?))
}
fn invoke(
    names: &Functions<'_>,
    f: &Function,
    args: &[Value],
    fuel: &mut u64,
    depth: usize,
) -> Result<Invocation> {
    invoke_traced(names, f, args, fuel, depth, &mut None, None)
}
/// Narrow data-only projection of the concrete original interpreter's
/// successful exclusive-array return. No postcondition synthesis or machine
/// addresses enter this oracle.
pub(crate) fn fixed_exclusive_array_effect(
    program: &Program,
    entry: &str,
    cells: &[Value],
    mut fuel: u64,
) -> Result<(Value, Vec<Value>)> {
    let names = call_graph(program)?;
    let f = names
        .get(entry)
        .ok_or_else(|| Stop::Trap("exclusive original helper absent".into()))?;
    let [formal] = f.params.as_slice() else {
        return trap("one original exclusive formal required");
    };
    let Some((element, len, true)) = f.locals.get(*formal).and_then(|l| l.ty.borrowed_array())
    else {
        return trap("exact original exclusive array formal required");
    };
    if !(1..=64).contains(&len)
        || cells.len() != len
        || !f.total
        || f.locals[*formal].mutable
        || f.ret != *element
        || !(element.is_integer() || *element == Ty::Bool)
        || fuel > 100_000
    {
        return trap("exclusive original helper/extent differs");
    }
    let invocation = invoke(
        &names,
        f,
        &[Value::ExclusiveArray(cells.to_vec())],
        &mut fuel,
        1,
    )?;
    let [(actual, Value::ExclusiveArray(post))] = invocation.exclusive.as_slice() else {
        return trap("exclusive original actual effect absent");
    };
    if *actual != 0 || post.len() != len {
        return trap("exclusive original actual effect identity/extent");
    }
    Ok((invocation.value, post.clone()))
}
// Keep trace event/aggregate snapshots and return-contract/exclusive-effect
// temporaries out of the recursively retained activation stack. Debug builds
// reserve temporaries for inactive match arms too; at the existing depth cap
// that used to exhaust the host test thread before the explicit StepLimit.
// These nonrecursive helpers run only at the same source boundaries as
// before and do not consume additional MIR fuel.
#[inline(never)]
fn observe_activation(
    trace: &mut Option<ScalarTrace<'_>>,
    f: &Function,
    args: &[Value],
    depth: usize,
    origin: Option<(usize, O0CallSiteId)>,
) -> Result<Option<usize>> {
    let activation = if let Some(trace) = trace
        .as_mut()
        .filter(|t| t.loop_events.is_none() && t.copy_events.is_none())
    {
        if depth > 8 {
            return Err(Stop::Limit);
        }
        let activation = trace.next;
        trace.next += 1;
        let function = trace.id(f)?;
        trace.emit(O0CallEvent::Enter {
            activation,
            parent: origin.map(|o| o.0),
            function,
            site: origin.map(|o| o.1),
            args: args.iter().map(scalar_word).collect::<Result<Vec<_>>>()?,
        })?;
        Some(activation)
    } else {
        None
    };
    Ok(activation)
}
#[inline(never)]
fn observe_destination(
    trace: &mut Option<ScalarTrace<'_>>,
    frame: &Frame<'_, '_>,
    dest: usize,
    ret: &Ty,
    activation: Option<usize>,
    site: Option<O0CallSiteId>,
) -> Result<()> {
    if let Some(trace) = trace.as_mut() {
        trace.emit(O0CallEvent::Destination {
            activation: activation.ok_or(Stop::Limit)?,
            site: site.ok_or(Stop::Limit)?,
            value: scalar_word(
                &frame.slots[dest]
                    .as_ref()
                    .ok_or_else(|| Stop::Trap("O0 source destination absent".into()))?
                    .clone()
                    .export(ret)?,
            )?,
        })?;
    }
    Ok(())
}
#[inline(never)]
fn observe_assignment(
    trace: &mut Option<ScalarTrace<'_>>,
    frame: &mut Frame<'_, '_>,
    pc: usize,
    stmt_index: usize,
    place: &Place,
    value: &Expr,
) -> Result<()> {
    let before = copy_snapshot(trace, frame)?;
    let rhs = frame.set(place, value, before.is_some())?;
    if let (Some(before), Some(rhs)) = (before, rhs) {
        copy_record(
            trace,
            crate::CopySourceEvent::Stage {
                site: crate::CopySourceSite::Assign {
                    block: pc,
                    statement: stmt_index,
                },
                before,
                rhs,
                after: copy_slots(frame)?,
            },
        )?;
    }
    Ok(())
}
#[inline(never)]
fn observe_branch(
    trace: &mut Option<ScalarTrace<'_>>,
    frame: &Frame<'_, '_>,
    pc: usize,
    condition_value: bool,
) -> Result<()> {
    if let Some(before) = copy_snapshot(trace, frame)? {
        copy_record(
            trace,
            crate::CopySourceEvent::Stage {
                site: crate::CopySourceSite::Branch { block: pc },
                rhs: Value::Bool(condition_value),
                after: before.clone(),
                before,
            },
        )?;
    }
    Ok(())
}
#[inline(never)]
fn finish_invocation(
    trace: &mut Option<ScalarTrace<'_>>,
    frame: &mut Frame<'_, '_>,
    f: &Function,
    pc: usize,
    expr: &Expr,
    activation: Option<usize>,
) -> Result<Invocation> {
    if expr.ty != f.ret {
        return trap("return type mismatch");
    }
    let value = frame.eval(expr, Mode::Machine)?;
    if let Some(before) = copy_snapshot(trace, frame)? {
        copy_record(
            trace,
            crate::CopySourceEvent::Stage {
                site: crate::CopySourceSite::Return { block: pc },
                rhs: value.clone().export(&expr.ty)?,
                after: before.clone(),
                before,
            },
        )?;
    }
    frame.result = Some(value.clone());
    for post in &f.ensures {
        frame.check(post, "postcondition false")?;
    }
    let mut exclusive = Vec::new();
    for (arg_index, &id) in f.params.iter().enumerate() {
        let ty = &f.locals[id].ty;
        if is_exclusive(ty) {
            let post = frame.slots[id]
                .clone()
                .ok_or_else(|| Stop::Trap("missing exclusive parameter state".into()))?;
            if ty.borrowed_slice().is_some() {
                let (
                    Some(Data::SliceReference {
                        ty: old_ty,
                        elements: old,
                    }),
                    Data::SliceReference {
                        ty: post_ty,
                        elements: new,
                    },
                ) = (&frame.entry[id], &post)
                else {
                    return trap("invalid exclusive slice effect");
                };
                if old_ty != post_ty || old.len() != new.len() {
                    return trap("exclusive slice effect length mismatch");
                }
            }
            exclusive.push((arg_index, post.export(ty)?));
        }
    }
    let value = value.export(&f.ret)?;
    if trace.as_ref().is_some_and(|t| t.loop_events.is_some()) {
        loop_event(
            trace,
            O0LoopEvent::Return {
                block: pc,
                word: loop_word(&value)?,
            },
        )?;
    }
    if let Some(trace) = trace
        .as_mut()
        .filter(|t| t.loop_events.is_none() && t.copy_events.is_none())
    {
        trace.emit(O0CallEvent::Return {
            activation: activation.ok_or(Stop::Limit)?,
            value: scalar_word(&value)?,
        })?;
    }
    Ok(Invocation {
        value,
        exclusive,
        activation,
    })
}

fn invoke_traced(
    names: &Functions<'_>,
    f: &Function,
    args: &[Value],
    fuel: &mut u64,
    depth: usize,
    trace: &mut Option<ScalarTrace<'_>>,
    origin: Option<(usize, O0CallSiteId)>,
) -> Result<Invocation> {
    if depth > MAX_CALL_DEPTH {
        return Err(Stop::Limit);
    }
    if f.params.len() != args.len() {
        return trap("argument count mismatch");
    }
    let mut slots = vec![None; f.locals.len()];
    for (&id, arg) in f.params.iter().zip(args) {
        let Some(local) = f.locals.get(id) else {
            return trap("invalid parameter index");
        };
        if slots[id].is_some() {
            return trap("duplicate parameter");
        }
        slots[id] = Some(Data::import(arg, &local.ty)?);
    }
    let mut frame = Frame {
        f,
        entry: slots.clone(),
        slots,
        result: None,
        fuel,
    };
    for e in &f.requires {
        frame.check(e, "precondition false")?;
    }
    let activation = observe_activation(trace, f, args, depth, origin)?;
    let mut pc = f.entry;
    loop {
        frame.tick()?;
        let block = f
            .blocks
            .get(pc)
            .ok_or_else(|| Stop::Trap("unknown block".into()))?;
        for e in &block.invariants {
            frame.check(e, "loop invariant false")?;
        }
        loop_event(trace, O0LoopEvent::Enter { block: pc })?;
        copy_record(trace, crate::CopySourceEvent::Enter(pc))?;
        for (stmt_index, s) in block.statements.iter().enumerate() {
            frame.tick()?;
            match s {
                Statement::Call {
                    dest,
                    function,
                    args,
                } => {
                    if trace.as_ref().is_some_and(|t| t.loop_events.is_some()) {
                        return trap("O0 loop trace cannot call");
                    }
                    let Some(&callee) = names.get(function.as_str()) else {
                        return trap("unknown callee");
                    };
                    let mut values = Vec::with_capacity(args.len());
                    let mut plans = Vec::with_capacity(args.len());
                    for arg in args {
                        let (value, plan) = frame.eval_call_arg(arg)?;
                        values.push(value);
                        plans.push(plan);
                    }
                    let site = if let Some(trace) = trace.as_ref() {
                        Some(O0CallSiteId {
                            caller: trace.id(f)?,
                            block: pc,
                            statement: stmt_index,
                            callee: trace.id(callee)?,
                            destination: *dest,
                        })
                    } else {
                        None
                    };
                    let call_origin = activation.zip(site);
                    let value = invoke_traced(
                        names,
                        callee,
                        &values,
                        frame.fuel,
                        depth + 1,
                        trace,
                        call_origin,
                    )
                    .map_err(|error| match error {
                        Stop::Limit => Stop::Limit,
                        Stop::Trap(inner) => Stop::Trap(format!(
                            "call {function} at block {pc} statement {stmt_index}: {inner}"
                        )),
                    })?;
                    // Unique call loans guarantee independent frame snapshots.
                    // Install exactly the successful exclusive post-state back
                    // into the original owners or forwarded parameter slots.
                    for (arg_index, post) in value.exclusive {
                        let arg = &args[arg_index];
                        let plan = plans[arg_index].take().ok_or_else(|| {
                            Stop::Trap("invalid exclusive call effect destination".into())
                        })?;
                        frame.apply_writeback(plan, &arg.ty, post)?;
                    }
                    if plans.iter().any(Option::is_some) {
                        return trap("missing exclusive call effect");
                    }
                    frame.slots[*dest] = Some(Data::import(&value.value, &callee.ret)?);
                    observe_destination(trace, &frame, *dest, &callee.ret, value.activation, site)?;
                }
                Statement::Assign { place, value } => {
                    observe_assignment(trace, &mut frame, pc, stmt_index, place, value)?
                }
                Statement::Check {
                    id,
                    kind,
                    predicate,
                    ..
                } => {
                    let tag = match kind {
                        CheckKind::Bounds => "bounds",
                        CheckKind::Overflow => "overflow",
                        CheckKind::Division => "division",
                        CheckKind::Shift => "shift",
                        CheckKind::Assertion => "assertion",
                    };
                    if !frame.eval(predicate, Mode::Spec)?.boolean()? {
                        return Err(Stop::Trap(format!("{tag} check #{id} false")));
                    }
                }
            }
        }
        match &block.terminator {
            Terminator::Goto(next) => {
                loop_event(
                    trace,
                    O0LoopEvent::Edge {
                        from: pc,
                        to: *next,
                        kind: O0LoopEdgeKind::Jump,
                    },
                )?;
                pc = *next;
            }
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let condition_value = frame.eval(condition, Mode::Machine)?.boolean()?;
                observe_branch(trace, &frame, pc, condition_value)?;
                let (to, kind) = if condition_value {
                    (*then_block, O0LoopEdgeKind::BranchTrue)
                } else {
                    (*else_block, O0LoopEdgeKind::BranchFalse)
                };
                loop_event(trace, O0LoopEvent::Edge { from: pc, to, kind })?;
                pc = to;
            }
            Terminator::Return(expr) => {
                return finish_invocation(trace, &mut frame, f, pc, expr, activation);
            }
            Terminator::Unreachable => return trap("unreachable executed"),
        }
    }
}

#[cfg(test)]
mod nested_sum_registry_tests {
    use super::*;

    #[test]
    fn expanded_nested_annotation_counts_inactive_zero_width_metadata_once() {
        let element = Ty::Record {
            name: "Element".into(),
            fields: vec![("byte".into(), Ty::U8)],
        };
        let inner = Ty::Sum {
            name: "Inner".into(),
            variants: vec![
                ("Empty".into(), vec![]),
                ("Zero".into(), vec![Ty::Array(Box::new(element), 0)]),
            ],
        };
        let outer = Ty::Sum {
            name: "Outer".into(),
            variants: vec![("Absent".into(), vec![]), ("Present".into(), vec![inner])],
        };
        // Outer, Inner, array, nominal record, scalar. Even the zero-length
        // inactive array charges its full type tree. Internal registration of
        // child identities does not charge it a second time.
        let mut registry = NominalRegistry::new();
        registry.remaining = 5;
        registry.register(&outer).unwrap();
        assert_eq!(registry.remaining, 0);
        assert_eq!(registry.types.len(), 3);
        assert!(registry.types.contains_key("Inner"));
        assert!(registry.types.contains_key("Element"));
        assert!(registry.register(&outer).is_err());
        let mut insufficient = NominalRegistry::new();
        insufficient.remaining = 4;
        assert!(insufficient.register(&outer).is_err());
        assert!(insufficient.types.is_empty());

        // The preexisting nonnested sum still charges one annotation, not
        // its scalar field metadata separately.
        let scalar = Ty::Sum {
            name: "Scalar".into(),
            variants: vec![("Data".into(), vec![Ty::U8])],
        };
        let mut ordinary = NominalRegistry::new();
        ordinary.remaining = 1;
        ordinary.register(&scalar).unwrap();
        assert_eq!(ordinary.remaining, 0);
    }
}
