//! Mathematical transition for lifting the existing checked String append
//! into the composed typed-owner profile. No MIR/native admission or runtime
//! effect is added here. The checked byte layout and distinct owner snapshots
//! are immutable inputs; only a successful transition returns a changed dst.
use crate::{
    NativeSequenceLayout, PreparedComposedTextGraph, SequenceByteError, TypedByteOwnerSnapshot,
};
use rable_mir::{
    Ty,
    owned_sequence::{FunctionId, LocalKind, OwnerFlavor},
};
use rable_semantics::resource_reference::ReserveResponse;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextAppendOutcome {
    Appended,
    CapacityExceeded,
    AllocationDenied,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedTextAppend {
    pub destination: TypedByteOwnerSnapshot,
    pub source: TypedByteOwnerSnapshot,
    pub outcome: TextAppendOutcome,
    /// False for an empty source, an in-capacity append, or a request beyond
    /// the profile bound. Missing required responses are inconclusive errors.
    pub response_consumed: bool,
}

/// One same-activation distinct-owner append, corresponding to the existing
/// language operation `string_try_append(&mut dst, &src)`. The source
/// snapshots are mathematical, not allocation or native execution authority.
/// The caller must bind their actual dynamic activation/owner ledger before
/// any eventual evaluator can adopt this transition.
pub fn model_composed_text_append(
    graph: &PreparedComposedTextGraph<'_>,
    function: FunctionId,
    dst: &TypedByteOwnerSnapshot,
    src: &TypedByteOwnerSnapshot,
    response: Option<ReserveResponse>,
) -> Result<ComposedTextAppend, SequenceByteError> {
    use SequenceByteError as E;
    let f = graph
        .verified_module()
        .module()
        .functions
        .get(function)
        .ok_or(E::WrongRole)?;
    if dst.local == src.local || dst.identity == src.identity || dst.shape != src.shape {
        return Err(E::WrongRole);
    }
    let layout = graph.layout(dst.shape).ok_or(E::WrongType)?;
    if layout.ty() != &Ty::U8 || layout.stride() != 1 {
        return Err(E::WrongType);
    }
    let check = |owner: &TypedByteOwnerSnapshot, mutable: bool| {
        let declared = f.locals.get(owner.local).ok_or(E::WrongRole)?;
        if owner.flavor != OwnerFlavor::Utf8Text
            || declared.kind != LocalKind::Owner(owner.owner_type())
            || (mutable && !declared.mutable)
        {
            return Err(E::WrongRole);
        }
        if owner.byte_capacity > layout.byte_capacity()
            || owner.initialized.len() as u64 > owner.byte_capacity
            || !crate::byte_utf8::valid_utf8(&owner.initialized)
        {
            return Err(E::Invariant);
        }
        Ok(())
    };
    check(dst, true)?;
    check(src, false)?;
    append_checked_text(layout, dst, src, response)
}

/// Shared checked prefix transaction; the internal ledger independently
/// checks the actual live role/activation and mutation permission first.
pub(crate) fn append_checked_text(
    layout: &NativeSequenceLayout<'_>,
    dst: &TypedByteOwnerSnapshot,
    src: &TypedByteOwnerSnapshot,
    response: Option<ReserveResponse>,
) -> Result<ComposedTextAppend, SequenceByteError> {
    use SequenceByteError as E;
    if dst.local == src.local
        || dst.identity == src.identity
        || dst.shape != src.shape
        || layout.ty() != &Ty::U8
        || layout.stride() != 1
        || [dst, src].iter().any(|o| {
            o.flavor != OwnerFlavor::Utf8Text
                || o.initialized.len() as u64 > o.byte_capacity
                || o.byte_capacity > layout.byte_capacity()
                || !crate::byte_utf8::valid_utf8(&o.initialized)
        })
    {
        return Err(E::Invariant);
    }
    let needed = (dst.initialized.len() as u64)
        .checked_add(src.initialized.len() as u64)
        .ok_or(E::Limit)?;
    let unchanged = |outcome, response_consumed| ComposedTextAppend {
        destination: dst.clone(),
        source: src.clone(),
        outcome,
        response_consumed,
    };
    if needed > layout.byte_capacity() {
        return Ok(unchanged(TextAppendOutcome::CapacityExceeded, false));
    }
    let growth = needed > dst.byte_capacity;
    if growth && response.ok_or(E::MissingResponse)? == ReserveResponse::Denied {
        return Ok(unchanged(TextAppendOutcome::AllocationDenied, true));
    }
    let mut result = unchanged(TextAppendOutcome::Appended, growth);
    result.destination.byte_capacity = dst.byte_capacity.max(needed);
    result
        .destination
        .initialized
        .extend_from_slice(&src.initialized);
    // Independent scalar grammar has already validated each full stream.
    // Recheck the postcondition at the publication boundary of this model.
    if !crate::byte_utf8::valid_utf8(&result.destination.initialized) {
        return Err(E::Invariant);
    }
    Ok(result)
}
