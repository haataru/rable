//! Hosted, fallible UTF-8 strings backed by the existing owned byte buffer.
//!
//! UTF-8 is a representation invariant, not an assertion about normalization,
//! graphemes, or text displayed by a particular client. This safe Rust module
//! does not introduce a source-level Rable String or native ABI.
use crate::{BufferError, Limits, OwnedBuffer};
use std::str::{self, Utf8Error};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InvalidUtf8 {
    /// Byte offset of the first invalid sequence (or incomplete tail).
    pub valid_up_to: usize,
    /// Length of the invalid sequence prefix, or None for an incomplete tail.
    pub error_len: Option<usize>,
}

impl From<Utf8Error> for InvalidUtf8 {
    fn from(error: Utf8Error) -> Self {
        Self {
            valid_up_to: error.valid_up_to(),
            error_len: error.error_len(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StringError {
    InvalidUtf8(InvalidUtf8),
    LengthOverflow,
    Buffer(BufferError),
}

impl From<BufferError> for StringError {
    fn from(error: BufferError) -> Self {
        Self::Buffer(error)
    }
}

/// On a failed consuming conversion the caller gets the same owned buffer,
/// including its initialized bytes, logical capacity, and storage limits.
#[derive(Debug)]
pub struct FromUtf8Failure {
    pub bytes: OwnedBuffer<u8>,
    pub error: InvalidUtf8,
}

/// Byte ranges are checked without silent rounding to scalar boundaries.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SliceError {
    Reversed,
    OutOfBounds,
    NotCharBoundary,
}

/// An owned, always well-formed UTF-8 byte sequence. No mutable byte view
/// (nor clone) is exposed. All allocating operations are explicit and fallible.
///
/// ```compile_fail,E0502
/// use rable_runtime::{Limits, text::OwnedString};
/// let limits = Limits { max_elements: 8, max_bytes: 8 };
/// let mut value = OwnedString::try_with_capacity(0, limits).unwrap();
/// let borrowed = value.as_str();
/// value.try_push_str("hello").unwrap();
/// assert_eq!(borrowed, "");
/// ```
///
/// ```compile_fail,E0382
/// use rable_runtime::{Limits, text::OwnedString};
/// let limits = Limits { max_elements: 8, max_bytes: 8 };
/// let value = OwnedString::try_with_capacity(0, limits).unwrap();
/// let bytes = value.into_bytes();
/// assert_eq!(value.byte_len(), 0); // owner consumed
/// ```
///
/// ```compile_fail,E0594
/// use rable_runtime::{Limits, text::OwnedString};
/// let limits = Limits { max_elements: 8, max_bytes: 8 };
/// let text = OwnedString::try_from_str("a", limits).unwrap();
/// text.as_bytes()[0] = 0xff; // no writable view
/// ```
#[derive(Debug)]
pub struct OwnedString {
    bytes: OwnedBuffer<u8>,
}

impl OwnedString {
    /// An empty UTF-8 string, with fallible reservation of the requested
    /// logical byte capacity. Capacity zero allocates no storage.
    pub fn try_with_capacity(capacity: usize, limits: Limits) -> Result<Self, StringError> {
        Ok(Self {
            bytes: OwnedBuffer::try_with_capacity(capacity, limits)?,
        })
    }

    /// Borrowed-byte constructor: validate the entire input before reserving.
    pub fn try_from_bytes(bytes: &[u8], limits: Limits) -> Result<Self, StringError> {
        let text = str::from_utf8(bytes).map_err(|error| StringError::InvalidUtf8(error.into()))?;
        Self::try_from_str(text, limits)
    }

    pub fn try_from_str(text: &str, limits: Limits) -> Result<Self, StringError> {
        let mut result = Self::try_with_capacity(text.len(), limits)?;
        result.append_reserved(text);
        Ok(result)
    }

    /// Consume an existing byte owner without copying or allocating.
    /// Invalid UTF-8 returns ownership unchanged.
    pub fn from_utf8(bytes: OwnedBuffer<u8>) -> Result<Self, FromUtf8Failure> {
        match str::from_utf8(bytes.initialized()) {
            Ok(_) => Ok(Self { bytes }),
            Err(error) => Err(FromUtf8Failure {
                bytes,
                error: error.into(),
            }),
        }
    }

    pub fn byte_len(&self) -> usize {
        self.bytes.initialized().len()
    }

    pub fn is_empty(&self) -> bool {
        self.byte_len() == 0
    }

    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.initialized()
    }

    pub fn as_str(&self) -> &str {
        // Use the checked standard-library conversion, not an unsafe
        // unchecked cast. All construction and mutation preserve this
        // invariant; Rust lends an immutable view tied to &self.
        str::from_utf8(self.as_bytes()).expect("OwnedString UTF-8 invariant")
    }

    pub fn slice(&self, start: usize, end: usize) -> Result<&str, SliceError> {
        if start > end {
            return Err(SliceError::Reversed);
        }
        if end > self.byte_len() {
            return Err(SliceError::OutOfBounds);
        }
        self.as_str()
            .get(start..end)
            .ok_or(SliceError::NotCharBoundary)
    }

    /// Ensure room for an additional number of bytes, not a scalar count.
    /// Failure preserves logical capacity and the complete initialized prefix.
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), StringError> {
        self.reserve_with(additional, |data, n| {
            data.try_reserve_exact(n)
                .map_err(|_| BufferError::AllocationFailed)
        })
    }

    fn reserve_with(
        &mut self,
        additional: usize,
        reserve: impl FnOnce(&mut Vec<u8>, usize) -> Result<(), BufferError>,
    ) -> Result<(), StringError> {
        let target = self
            .byte_len()
            .checked_add(additional)
            .ok_or(StringError::LengthOverflow)?;
        if target > self.capacity() {
            self.bytes.grow_with(target, reserve)?;
        }
        Ok(())
    }

    /// Append UTF-8 text. Reservation failure occurs before mutation.
    pub fn try_push_str(&mut self, text: &str) -> Result<(), StringError> {
        self.push_with(text, |data, n| {
            data.try_reserve_exact(n)
                .map_err(|_| BufferError::AllocationFailed)
        })
    }

    fn push_with(
        &mut self,
        text: &str,
        reserve: impl FnOnce(&mut Vec<u8>, usize) -> Result<(), BufferError>,
    ) -> Result<(), StringError> {
        self.reserve_with(text.len(), reserve)?;
        self.append_reserved(text);
        Ok(())
    }

    // Private to the runtime: OwnedBuffer's checked reservation has already
    // established logical capacity <= physical Vec capacity, and initialized
    // length + text.len() <= logical capacity. For u8 Copy elements there is
    // no user destructor or clone callback. Extending cannot allocate after
    // this check. Only complete validated strings are appended.
    fn append_reserved(&mut self, text: &str) {
        debug_assert!(text.len() <= self.capacity() - self.byte_len());
        self.bytes.data.extend_from_slice(text.as_bytes());
    }

    /// A complete validated byte sequence; incomplete tails are rejected,
    /// never silently replaced or held as a hidden invalid internal string.
    pub fn try_push_bytes(&mut self, bytes: &[u8]) -> Result<(), StringError> {
        let text = str::from_utf8(bytes).map_err(|error| StringError::InvalidUtf8(error.into()))?;
        self.try_push_str(text)
    }

    /// Append one Unicode scalar via stack-local UTF-8 encoding.
    pub fn try_push_char(&mut self, scalar: char) -> Result<(), StringError> {
        let mut encoded = [0; 4];
        self.try_push_str(scalar.encode_utf8(&mut encoded))
    }

    /// Consume the string and transfer the same byte allocation to the caller.
    /// Mutating that owner can invalidate UTF-8, so converting back validates.
    pub fn into_bytes(self) -> OwnedBuffer<u8> {
        self.bytes
    }

    pub fn release(self) {
        drop(self);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const fn quota(bytes: usize) -> Limits {
        Limits {
            max_elements: bytes,
            max_bytes: bytes,
        }
    }

    fn assert_same(text: &OwnedString, before: &str, capacity: usize) {
        assert_eq!(text.as_str(), before);
        assert_eq!(text.byte_len(), before.len());
        assert_eq!(text.capacity(), capacity);
    }

    #[test]
    fn empty_capacity_and_byte_count_not_scalar_count() {
        let mut text = OwnedString::try_with_capacity(0, quota(24)).unwrap();
        assert!(text.is_empty());
        assert_eq!(text.capacity(), 0);
        text.try_push_str("").unwrap();
        text.try_reserve(0).unwrap();
        assert_same(&text, "", 0);

        text.try_reserve(20).unwrap();
        text.try_push_str("a\0").unwrap();
        text.try_push_char('\u{e9}').unwrap();
        text.try_push_char('\u{20ac}').unwrap();
        text.try_push_char('\u{1f600}').unwrap();
        assert_same(&text, "a\0\u{e9}\u{20ac}\u{1f600}", 20);
        assert_eq!(text.byte_len(), 11);
        assert_eq!(text.as_str().chars().count(), 5);
    }

    #[test]
    fn exact_slice_boundaries_and_empty_slices() {
        let text = OwnedString::try_from_str("a\u{e9}\u{20ac}\u{1f600}z", quota(32)).unwrap();
        for start in 0..=text.byte_len() {
            for end in start..=text.byte_len() {
                let actual = text.slice(start, end);
                let reference = text.as_str().get(start..end);
                assert_eq!(actual.ok(), reference);
            }
        }
        assert_eq!(text.slice(2, 2), Err(SliceError::NotCharBoundary));
        assert_eq!(text.slice(3, 3), Ok(""));
        assert_eq!(text.slice(5, 2), Err(SliceError::Reversed));
        assert_eq!(text.slice(0, usize::MAX), Err(SliceError::OutOfBounds));
        assert_eq!(text.slice(text.byte_len(), text.byte_len()), Ok(""));
    }

    #[test]
    fn invalid_and_quota_failures_preserve_bytes_and_capacity() {
        let mut text = OwnedString::try_from_str("\u{e9}", quota(6)).unwrap();
        let initial_capacity = text.capacity();
        assert_eq!(
            text.try_push_bytes(&[0xF0, 0x9F]),
            Err(StringError::InvalidUtf8(InvalidUtf8 {
                valid_up_to: 0,
                error_len: None
            }))
        );
        assert_same(&text, "\u{e9}", initial_capacity);
        assert_eq!(
            text.try_push_str("\u{1f600}z"),
            Err(StringError::Buffer(BufferError::LimitExceeded))
        );
        assert_same(&text, "\u{e9}", initial_capacity);
        assert_eq!(
            text.try_reserve(usize::MAX),
            Err(StringError::LengthOverflow)
        );
        assert_same(&text, "\u{e9}", initial_capacity);
        text.try_push_char('\u{1f600}').unwrap();
        assert_same(&text, "\u{e9}\u{1f600}", 6);
        assert_eq!(
            text.try_push_char('z'),
            Err(StringError::Buffer(BufferError::LimitExceeded))
        );
        assert_same(&text, "\u{e9}\u{1f600}", 6);
    }

    #[test]
    fn explicit_allocator_denial_and_success_without_growth() {
        let mut text = OwnedString::try_from_str("a", quota(128)).unwrap();
        let capacity = text.capacity();
        let physical = text.bytes.data.capacity();
        let additional = physical + 1 - text.byte_len();
        let attempted = "b".repeat(additional);
        assert_eq!(
            text.push_with(&attempted, |_, _| Err(BufferError::AllocationFailed)),
            Err(StringError::Buffer(BufferError::AllocationFailed))
        );
        assert_same(&text, "a", capacity);
        text.try_reserve(8).unwrap();
        let reserved = text.capacity();
        text.push_with("\u{20ac}", |_, _| panic!("already reserved"))
            .unwrap();
        assert_same(&text, "a\u{20ac}", reserved);
    }

    #[test]
    fn consuming_conversion_returns_invalid_owner_and_revalidates() {
        let mut bytes = OwnedBuffer::try_with_capacity(6, quota(9)).unwrap();
        for b in [b'a', 0xC0, 0xAF] {
            bytes.try_push(b).unwrap();
        }
        let failure = OwnedString::from_utf8(bytes).unwrap_err();
        assert_eq!(
            failure.error,
            InvalidUtf8 {
                valid_up_to: 1,
                error_len: Some(1)
            }
        );
        let mut bytes = failure.bytes;
        assert_eq!(bytes.initialized(), &[b'a', 0xC0, 0xAF]);
        assert_eq!(bytes.capacity(), 6);
        bytes.initialized_mut()[1..].copy_from_slice("\u{e9}".as_bytes());
        let mut text = OwnedString::from_utf8(bytes).unwrap();
        assert_same(&text, "a\u{e9}", 6);
        text.try_push_char('!').unwrap();
        let mut returned = text.into_bytes();
        assert_eq!(returned.initialized(), "a\u{e9}!".as_bytes());
        assert_eq!(returned.capacity(), 6);
        returned.initialized_mut()[0] = 0xff;
        let failure = OwnedString::from_utf8(returned).unwrap_err();
        assert_eq!(failure.error.valid_up_to, 0);
        assert_eq!(failure.bytes.initialized(), &[0xff, 0xc3, 0xa9, b'!']);
        assert_eq!(failure.bytes.capacity(), 6);
    }

    #[test]
    fn invalid_utf8_errors_match_reference_for_every_two_byte_input() {
        for a in 0..=255 {
            for b in 0..=255 {
                let bytes = [a, b];
                match str::from_utf8(&bytes) {
                    Ok(expected) => {
                        let text = OwnedString::try_from_bytes(&bytes, quota(2)).unwrap();
                        assert_same(&text, expected, 2);
                    }
                    Err(error) => {
                        assert_eq!(
                            OwnedString::try_from_bytes(&bytes, quota(0)).unwrap_err(),
                            StringError::InvalidUtf8(error.into())
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn utf8_edge_sequences_and_invalid_append_match_reference() {
        // Overlongs, surrogates, excessive scalar values, invalid starts,
        // truncation, noncharacters, BMP and supplementary boundaries.
        let cases: &[&[u8]] = &[
            b"",
            b"\0",
            b"\x7f",
            b"\xc2\x80",
            b"\xdf\xbf",
            b"\xe0\xa0\x80",
            b"\xed\x9f\xbf",
            b"\xee\x80\x80",
            b"\xef\xbf\xbf",
            b"\xf0\x90\x80\x80",
            b"\xf4\x8f\xbf\xbf",
            b"\xc0\x80",
            b"\xed\xa0\x80",
            b"\xf4\x90\x80\x80",
            b"\xf5\x80\x80\x80",
            b"a\xe2\x82",
            b"\x80",
            b"\xff",
            b"\xc2A",
        ];
        for &bytes in cases {
            let mut text = OwnedString::try_from_str("prefix", quota(32)).unwrap();
            let original_capacity = text.capacity();
            match str::from_utf8(bytes) {
                Ok(valid) => {
                    let expected = ["prefix", valid].concat();
                    text.try_push_bytes(bytes).unwrap();
                    assert_eq!(text.as_str(), expected);
                    assert_eq!(text.byte_len(), expected.len());
                }
                Err(error) => {
                    assert_eq!(
                        text.try_push_bytes(bytes),
                        Err(StringError::InvalidUtf8(error.into()))
                    );
                    assert_same(&text, "prefix", original_capacity);
                }
            }
        }
    }

    #[test]
    fn all_unicode_scalars_append_as_reference_utf8_within_logical_capacity() {
        // A pre-reserved bound avoids quadratic growth. No per-scalar
        // string revalidation is performed by mutation.
        let capacity = 0x110000 * 4;
        let mut text = OwnedString::try_with_capacity(capacity, quota(capacity)).unwrap();
        let mut expected = String::with_capacity(capacity);
        for code in 0..=0x10ffff {
            if let Some(ch) = char::from_u32(code) {
                text.try_push_char(ch).unwrap();
                expected.push(ch);
            }
        }
        assert_eq!(text.as_bytes(), expected.as_bytes());
        assert_eq!(text.byte_len(), expected.len());
        assert_eq!(text.as_str(), expected);
        assert_eq!(text.capacity(), capacity);
    }
}
