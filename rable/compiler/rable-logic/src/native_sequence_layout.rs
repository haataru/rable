//! Evidence-only byte layout for a deliberately narrow closed Vec<T> profile.
//! This describes serialized values, not Rust struct layout, pointers, an
//! allocation guarantee, or permission to emit or execute a program.

use crate::{SequenceSite, VerifiedSequenceModule};
use rable_mir::Ty;
use rable_mir::owned_sequence::{self as ir, Exit, FunctionResult, Op, ShapeId, Value};

const MAX_BYTES_PER_OWNER: u64 = 512;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeSequenceLayoutError {
    InvalidProofBinding,
    UnsupportedModule,
    UnsupportedEntry,
    UnsupportedShape(ShapeId),
    LayoutLimit(ShapeId),
    UnsupportedOperation(SequenceSite),
}

/// A leaf in declaration order. The entire shape's exact nominal identity
/// remains in the immutable verified module; equal widths do not equate types.
#[derive(Debug)]
pub struct NativeSequenceLeaf<'a> {
    field: Option<usize>,
    ty: &'a Ty,
    offset: u64,
    width: u64,
}

impl NativeSequenceLeaf<'_> {
    /// None denotes a scalar element; Some is the immediate field index.
    pub fn field(&self) -> Option<usize> {
        self.field
    }
    pub fn ty(&self) -> &Ty {
        self.ty
    }
    pub fn offset(&self) -> u64 {
        self.offset
    }
    pub fn width(&self) -> u64 {
        self.width
    }
}

#[derive(Debug)]
pub struct NativeSequenceLayout<'a> {
    ty: &'a Ty,
    leaves: Vec<NativeSequenceLeaf<'a>>,
    stride: u64,
    element_capacity: u64,
    byte_capacity: u64,
}

impl NativeSequenceLayout<'_> {
    pub fn ty(&self) -> &Ty {
        self.ty
    }
    pub fn leaves(&self) -> &[NativeSequenceLeaf<'_>] {
        &self.leaves
    }
    pub fn stride(&self) -> u64 {
        self.stride
    }
    /// Dense serialized bytes do not require a typed native load alignment.
    pub fn alignment(&self) -> u64 {
        1
    }
    pub fn element_capacity(&self) -> u64 {
        self.element_capacity
    }
    pub fn byte_capacity(&self) -> u64 {
        self.byte_capacity
    }
    /// An outside-profile count is not an ordinary allocator failure.
    pub fn byte_count(&self, elements: u64) -> Option<u64> {
        if elements > self.element_capacity {
            return None;
        }
        elements.checked_mul(self.stride)
    }

    /// Layout of one initialized element, not permission to read raw memory.
    /// Spare-capacity indices and malformed extents are rejected.
    pub fn initialized_element_range(
        &self,
        index: u64,
        initialized: u64,
    ) -> Option<std::ops::Range<u64>> {
        if index >= initialized {
            return None;
        }
        let extent = self.byte_count(initialized)?;
        let start = self.byte_count(index)?;
        let end = start.checked_add(self.stride)?;
        (end <= extent).then_some(start..end)
    }

    /// Mathematical canonical byte encoding of a complete typed copy value.
    /// Signed values use their exact-width two's-complement bits; bool is 0/1.
    /// No representation bytes are taken from the host or a runtime buffer.
    pub fn encode_copy_bytes(&self, value: &Value) -> Option<Vec<u8>> {
        ir::validate_value(self.ty, value).ok()?;
        let mut bytes = Vec::with_capacity(self.stride as usize);
        match value {
            Value::Record { fields, .. } => {
                for item in fields {
                    encode_scalar(item, &mut bytes)?;
                }
            }
            scalar => encode_scalar(scalar, &mut bytes)?,
        }
        (bytes.len() as u64 == self.stride).then_some(bytes)
    }

    /// Inverse on the canonical complete element extent only. A nominal
    /// value is reconstructed from this immutable type, never from a caller
    /// supplied tag or the apparent size of a buffer. Invalid bool bytes
    /// and short or trailing storage are not silently normalized.
    pub fn decode_copy_bytes(&self, bytes: &[u8]) -> Option<Value> {
        if bytes.len() as u64 != self.stride {
            return None;
        }
        let mut fields = Vec::with_capacity(self.leaves.len());
        for leaf in &self.leaves {
            let start = usize::try_from(leaf.offset).ok()?;
            let end = usize::try_from(leaf.offset.checked_add(leaf.width)?).ok()?;
            fields.push(decode_scalar(leaf.ty, bytes.get(start..end)?)?);
        }
        let value = match self.ty {
            Ty::Record { name, .. } => Value::Record {
                name: name.clone(),
                fields,
            },
            _ if fields.len() == 1 => fields.pop()?,
            _ => return None,
        };
        ir::validate_value(self.ty, &value).ok()?;
        Some(value)
    }
}

fn encode_scalar(value: &Value, bytes: &mut Vec<u8>) -> Option<()> {
    match value {
        Value::I8(v) => bytes.extend(v.to_le_bytes()),
        Value::I16(v) => bytes.extend(v.to_le_bytes()),
        Value::I32(v) => bytes.extend(v.to_le_bytes()),
        Value::I64(v) => bytes.extend(v.to_le_bytes()),
        Value::U8(v) => bytes.extend(v.to_le_bytes()),
        Value::U16(v) => bytes.extend(v.to_le_bytes()),
        Value::U32(v) => bytes.extend(v.to_le_bytes()),
        Value::U64(v) => bytes.extend(v.to_le_bytes()),
        Value::Bool(v) => bytes.push(u8::from(*v)),
        Value::Record { .. } | Value::Array(_) => return None,
    }
    Some(())
}

fn scalar_width(ty: &Ty) -> Option<u64> {
    match ty {
        Ty::I8 | Ty::U8 | Ty::Bool => Some(1),
        Ty::I16 | Ty::U16 => Some(2),
        Ty::I32 | Ty::U32 => Some(4),
        Ty::I64 | Ty::U64 => Some(8),
        _ => None,
    }
}

fn decode_scalar(ty: &Ty, bytes: &[u8]) -> Option<Value> {
    Some(match ty {
        Ty::I8 => Value::I8(i8::from_le_bytes(bytes.try_into().ok()?)),
        Ty::I16 => Value::I16(i16::from_le_bytes(bytes.try_into().ok()?)),
        Ty::I32 => Value::I32(i32::from_le_bytes(bytes.try_into().ok()?)),
        Ty::I64 => Value::I64(i64::from_le_bytes(bytes.try_into().ok()?)),
        Ty::U8 => Value::U8(u8::from_le_bytes(bytes.try_into().ok()?)),
        Ty::U16 => Value::U16(u16::from_le_bytes(bytes.try_into().ok()?)),
        Ty::U32 => Value::U32(u32::from_le_bytes(bytes.try_into().ok()?)),
        Ty::U64 => Value::U64(u64::from_le_bytes(bytes.try_into().ok()?)),
        Ty::Bool => Value::Bool(match bytes {
            [0] => false,
            [1] => true,
            _ => return None,
        }),
        _ => return None,
    })
}

pub(crate) fn layout<'a>(
    shape: ShapeId,
    ty: &'a Ty,
    checked: &ir::ElementShape,
) -> Result<NativeSequenceLayout<'a>, NativeSequenceLayoutError> {
    use NativeSequenceLayoutError::*;
    let mut leaves = Vec::new();
    let mut stride = 0u64;
    let mut append = |field, ty: &'a Ty| {
        let width = scalar_width(ty).ok_or(UnsupportedShape(shape))?;
        let offset = stride;
        stride = stride.checked_add(width).ok_or(LayoutLimit(shape))?;
        leaves.push(NativeSequenceLeaf {
            field,
            ty,
            offset,
            width,
        });
        Ok(())
    };
    match ty {
        Ty::Record { fields, .. } if !fields.is_empty() => {
            for (index, (_, field)) in fields.iter().enumerate() {
                append(Some(index), field)?;
            }
        }
        ty if scalar_width(ty).is_some() => append(None, ty)?,
        _ => return Err(UnsupportedShape(shape)),
    }
    // The logical cap is authoritative. Physical size is a separate bound,
    // derived only after checking the exact scalar leaves of the proved type.
    if stride == 0 || leaves.len() != checked.leaves || leaves.len() != checked.cost {
        return Err(InvalidProofBinding);
    }
    let byte_capacity = checked.cap.checked_mul(stride).ok_or(LayoutLimit(shape))?;
    if byte_capacity > MAX_BYTES_PER_OWNER {
        return Err(LayoutLimit(shape));
    }
    Ok(NativeSequenceLayout {
        ty,
        leaves,
        stride,
        element_capacity: checked.cap,
        byte_capacity,
    })
}

/// The old byte profiles understand only an exact raw vector owner. A
/// validated text owner shares the U8 element shape but not the owning role.
/// Never erase its flavor, nor treat a loan as an owned vector.
pub(crate) fn vector_owner_shape(kind: ir::LocalKind) -> Option<ShapeId> {
    match kind {
        ir::LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => Some(owner.shape),
        _ => None,
    }
}

/// Immutable evidence bound to exactly one verified closed graph. No native
/// consumer exists. In particular no user-supplied shape/schedule or raw
/// runtime descriptor can acquire this token's authority.
#[derive(Debug)]
pub struct PreparedNativeSequence<'a> {
    verified: &'a VerifiedSequenceModule,
    layouts: Vec<NativeSequenceLayout<'a>>,
}

impl PreparedNativeSequence<'_> {
    pub fn verified_module(&self) -> &VerifiedSequenceModule {
        self.verified
    }
    pub fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
        self.layouts.get(shape)
    }
}

/// Check only preparation compatibility. All actual calls, owner return,
/// conditional pop/replace, and even dead unsupported operations remain
/// outside this initial one-frame profile. There is no executable admission.
pub fn prepare_native_sequence_layout(
    verified: &VerifiedSequenceModule,
) -> Result<PreparedNativeSequence<'_>, NativeSequenceLayoutError> {
    prepare_one_frame_layout(verified, OneFrameProfile::Native)
}

/// Separate internal layout modes. Neither mutation model can expose this
/// native-shaped layout token as executable admission evidence.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum OneFrameProfile {
    Native,
    ReplaceModel,
    PopModel,
    MixedModel,
}
/// Private representation preparation for the isolated mutation models.
/// The existing public entry only passes Native.
pub(crate) fn prepare_one_frame_layout(
    verified: &VerifiedSequenceModule,
    profile: OneFrameProfile,
) -> Result<PreparedNativeSequence<'_>, NativeSequenceLayoutError> {
    use NativeSequenceLayoutError::*;
    let module = verified.module();
    let checked = ir::check_module(module).map_err(|_| InvalidProofBinding)?;
    if &checked != verified.bounds() || module.shapes.len() != checked.shapes.len() {
        return Err(InvalidProofBinding);
    }
    if module.functions.len() != 1 || module.entry != 0 {
        return Err(UnsupportedModule);
    }
    let main = &module.functions[0];
    if main.locals.iter().any(|local| {
        !matches!(local.kind, ir::LocalKind::Value(_)) && vector_owner_shape(local.kind).is_none()
    }) {
        return Err(UnsupportedModule);
    }
    // First executable candidate (future work) would have a scalar exit
    // status, never an externally returned aggregate or owner.
    let FunctionResult::Copy(result) = main.result else {
        return Err(UnsupportedEntry);
    };
    if main.name != "main" || !main.params.is_empty() || module.shapes.get(result) != Some(&Ty::U8)
    {
        return Err(UnsupportedEntry);
    }

    let layouts = module
        .shapes
        .iter()
        .zip(&checked.shapes)
        .enumerate()
        .map(|(index, (ty, info))| layout(index, ty, info))
        .collect::<Result<Vec<_>, _>>()?;

    for (block, body) in main.blocks.iter().enumerate() {
        for (op, instruction) in body.ops.iter().enumerate() {
            match instruction {
                Op::Copy { .. }
                | Op::Project { .. }
                | Op::Empty { .. }
                | Op::ReserveTo { .. }
                | Op::Push { .. }
                | Op::At { .. }
                | Op::Len { .. }
                | Op::Move { .. }
                | Op::Drop { .. } => (),
                Op::Call { .. }
                | Op::TextLen { .. }
                | Op::TextAt { .. }
                | Op::TextAppend { .. }
                | Op::IntoBytes { .. } => {
                    return Err(UnsupportedOperation(SequenceSite {
                        block,
                        op: Some(op),
                    }));
                }
            }
        }
        match &body.exit {
            Exit::Goto(_) | Exit::Branch { .. } | Exit::Return(Some(_)) => (),
            Exit::TryReplace { .. }
                if matches!(
                    profile,
                    OneFrameProfile::ReplaceModel | OneFrameProfile::MixedModel
                ) => {}
            Exit::TryPop { .. }
                if matches!(
                    profile,
                    OneFrameProfile::PopModel | OneFrameProfile::MixedModel
                ) => {}
            Exit::Return(None)
            | Exit::ReturnOwner(_)
            | Exit::TryPop { .. }
            | Exit::TryReplace { .. }
            | Exit::TryFromUtf8 { .. } => {
                return Err(UnsupportedOperation(SequenceSite { block, op: None }));
            }
        }
    }

    Ok(PreparedNativeSequence { verified, layouts })
}
