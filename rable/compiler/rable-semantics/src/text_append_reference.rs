//! Independent initialized-text append reference. This is an abstract
//! string operation, not a physical allocator or native process model.
use crate::resource_reference::ReserveResponse;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TextAppendReferenceError {
    InvalidPrefix,
    InvalidCapacity,
    MissingResponse,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextAppendReference {
    pub bytes: Vec<u8>,
    pub capacity: u64,
    pub accepted: bool,
    pub consumed: bool,
}

/// Reference independent of the proof checker's UTF-8 scalar grammar:
/// validates with Rust strings and uses string concatenation.
pub fn append_text_reference(
    dst: &[u8],
    dst_capacity: u64,
    src: &[u8],
    src_capacity: u64,
    limit: u64,
    response: Option<ReserveResponse>,
) -> Result<TextAppendReference, TextAppendReferenceError> {
    use TextAppendReferenceError as E;
    let a = std::str::from_utf8(dst).map_err(|_| E::InvalidPrefix)?;
    let b = std::str::from_utf8(src).map_err(|_| E::InvalidPrefix)?;
    if a.len() as u64 > dst_capacity
        || b.len() as u64 > src_capacity
        || dst_capacity > limit
        || src_capacity > limit
    {
        return Err(E::InvalidCapacity);
    }
    let n = (a.len() as u64)
        .checked_add(b.len() as u64)
        .ok_or(E::InvalidCapacity)?;
    let old = |consumed| TextAppendReference {
        bytes: dst.to_vec(),
        capacity: dst_capacity,
        accepted: false,
        consumed,
    };
    if n > limit {
        return Ok(old(false));
    }
    let consumed = n > dst_capacity;
    if consumed && response.ok_or(E::MissingResponse)? == ReserveResponse::Denied {
        return Ok(old(true));
    }
    let mut text = a.to_owned();
    text.push_str(b);
    Ok(TextAppendReference {
        bytes: text.into_bytes(),
        capacity: dst_capacity.max(n),
        accepted: true,
        consumed,
    })
}
