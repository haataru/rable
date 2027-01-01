//! Private deterministic ET_REL call-relocation/import scaffold. It serializes
//! only explicitly catalogued E8 rel32 call sites and scalar companion
//! identities. It neither resolves external addresses nor grants source/ABI
//! admission, general object linkage, publication, or executable permission.
#[cfg(any(test, feature = "own-o0-line-model"))]
use super::word_width::{Signedness, Width, WordKind};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(any(test, feature = "own-o0-line-model"))]
pub(super) fn word(kind: WordKind) -> Word {
    use Signedness::*;
    use Width::*;
    match kind {
        WordKind::Bool => Word::Bool,
        WordKind::Integer {
            width: W8,
            sign: Unsigned,
        } => Word::U8,
        WordKind::Integer {
            width: W16,
            sign: Unsigned,
        } => Word::U16,
        WordKind::Integer {
            width: W32,
            sign: Unsigned,
        } => Word::U32,
        WordKind::Integer {
            width: W64,
            sign: Unsigned,
        } => Word::U64,
        WordKind::Integer {
            width: W8,
            sign: Signed,
        } => Word::I8,
        WordKind::Integer {
            width: W16,
            sign: Signed,
        } => Word::I16,
        WordKind::Integer {
            width: W32,
            sign: Signed,
        } => Word::I32,
        WordKind::Integer {
            width: W64,
            sign: Signed,
        } => Word::I64,
    }
}

const HEADER: usize = 64;
const SHDR: usize = 64;
const SYMBOL: usize = 24;
const RELA: usize = 24;
const SECTION_COUNT: usize = 7;
const TEXT_LIMIT: usize = 1024 * 1024;
const ID_LIMIT: usize = 64;
const CALL_LIMIT: usize = 4096;
const IDENT: [u8; 16] = [0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
const SH_NAMES: &[u8] = b"\0.text\0.rela.text\0.symtab\0.strtab\0.shstrtab\0.note.GNU-stack\0";
const R_X86_64_PC32: u64 = 2;
const CALL_ADDEND: i64 = -4;

/// Exact nominal owner and lender wire roles for Text/loan object catalogs.
/// ELF itself cannot carry these source types; the retained typed catalog does.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct TypedOwnerWire {
    pub(super) shape: u16,
    pub(super) utf8: bool,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct TypedLoanWire {
    pub(super) shape: u16,
    pub(super) exclusive: bool,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Word {
    U8,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    U16,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    U32,
    U64,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    I8,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    I16,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    I32,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    I64,
    Bool,
    // Runtime machine-wire roles; never a source Copy word or pointer.
    BufferHandle,
    HandleOrError,
    StatusOrError,
    ByteOrError,
    CountOrError,
    TakeOwner,
    SharedLoan,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    ExclusiveLoan,
    OwnedResult,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    UnitResult,
    // Closed collection runtime wires, not source scalar kinds.
    HeapHandle,
    HeapCreateHandle,
    HeapReserveStatus,
    HeapDropStatus,
    HeapMapPutPair,
    HeapMapLookupPair,
    HeapSetInsertPair,
    HeapSetPresencePair,
    TypedOwnerTake(TypedOwnerWire),
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    TypedOwnerResult {
        owner: TypedOwnerWire,
        transfer: bool,
    },
    TypedLoan(TypedLoanWire),
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    TypedLoanToken(TypedLoanWire),
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation signature catalog for test-only producers"
        )
    )]
    TypedLoanPair(TypedLoanWire, TypedLoanWire),
    HeapCursorToken,
    HeapCursorOutputPair,
    HeapCursorPresence,
    HeapCursorEndStatus,
    // Distinct implicit byte-buffer wires; no source or typed-graph alias.
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitCapacity,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitHandle,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitByte,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitIndex,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitCount,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitStart,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitHandleOrDenial,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitStatus,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitByteOrError,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitCountOrError,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitBoolOrError,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitStdinResponse,
    #[cfg(any(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-file-buffer-model"
    ))]
    ImplicitWriteResponse,
    #[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
    BulkStreamRemaining,
    #[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
    BulkStreamCountOrError,
    // Distinct hosted File capability wires; not raw pointers or byte owners.
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    FilePathOwner,
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    FileToken,
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    FileByteOwner,
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    FileOneByteRequest,
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    FileValidity,
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    FileTaggedTokenOrOpenError,
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    FileCountOrHostError,
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    FileCloseStatus,
    // Private caller-owned aggregate result pointer and zero sentinel.
    // These are not source integer lanes and cannot enter scalar envelopes.
    HiddenResultSlot,
    HiddenResultSentinel,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Signature {
    pub(super) params: Vec<Word>,
    pub(super) result: Word,
}
impl Signature {
    fn check(&self) -> Result<(), String> {
        if self.params.len() > 8 {
            return Err("O0 reloc object scalar signature exceeds eight-word ABI".into());
        }
        Ok(())
    }
    fn legacy(&self) -> bool {
        self.params.len() <= 6
            && self
                .params
                .iter()
                .chain([&self.result])
                .all(|w| matches!(w, Word::U64 | Word::Bool))
    }
    fn checked_copy(&self) -> bool {
        if self.result == Word::HiddenResultSentinel
            && self.params.first() == Some(&Word::HiddenResultSlot)
        {
            let scalar = Self {
                params: self.params[1..].to_vec(),
                result: Word::U64,
            };
            scalar.scalar()
        } else {
            self.scalar()
        }
    }
    fn scalar(&self) -> bool {
        self.params.iter().chain([&self.result]).all(|w| {
            matches!(
                w,
                Word::U8
                    | Word::U16
                    | Word::U32
                    | Word::U64
                    | Word::I8
                    | Word::I16
                    | Word::I32
                    | Word::I64
                    | Word::Bool
            )
        })
    }
}
/// Exact unchanged compiler-owned base buffer runtime symbols. Reserved IDs
/// are disjoint from source IDs in the first one-frame resource adapter.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum RuntimeImport {
    New,
    Grow,
    Push,
    Read,
    Write,
    Len,
    Cap,
    Release,
}
impl RuntimeImport {
    pub(super) const ALL: [Self; 8] = [
        Self::New,
        Self::Grow,
        Self::Push,
        Self::Read,
        Self::Write,
        Self::Len,
        Self::Cap,
        Self::Release,
    ];
    pub(super) fn id(self) -> usize {
        48 + self as usize
    }
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::New => "rable_buffer_new",
            Self::Grow => "rable_buffer_grow",
            Self::Push => "rable_buffer_push",
            Self::Read => "rable_buffer_read",
            Self::Write => "rable_buffer_write",
            Self::Len => "rable_buffer_len",
            Self::Cap => "rable_buffer_cap",
            Self::Release => "rable_buffer_release",
        }
    }
    pub(super) fn signature(self) -> Signature {
        use Word::*;
        let (params, result) = match self {
            Self::New => (vec![U64], HandleOrError),
            Self::Grow => (vec![BufferHandle, U64], StatusOrError),
            Self::Push => (vec![BufferHandle, U8], StatusOrError),
            Self::Read => (vec![BufferHandle, U64], ByteOrError),
            Self::Write => (vec![BufferHandle, U64, U8], StatusOrError),
            Self::Len | Self::Cap => (vec![BufferHandle], CountOrError),
            Self::Release => (vec![BufferHandle], StatusOrError),
        };
        Signature { params, result }
    }
    fn from_id(id: usize) -> Option<Self> {
        Self::ALL.into_iter().find(|r| r.id() == id)
    }
    pub(super) fn graph_id(self) -> usize {
        64 + self as usize
    }
    fn from_graph_id(id: usize) -> Option<Self> {
        Self::ALL.into_iter().find(|r| r.graph_id() == id)
    }
}
/// Fixed collection imports. Map and Set share some symbol spellings but
/// have distinct two-word result semantics; never equate their wire modes.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum HeapRuntimeImport {
    Create,
    Reserve,
    Put,
    SetInsert,
    Get,
    Remove,
    Drop,
}
impl HeapRuntimeImport {
    pub(super) const ALL: [Self; 7] = [
        Self::Create,
        Self::Reserve,
        Self::Put,
        Self::SetInsert,
        Self::Get,
        Self::Remove,
        Self::Drop,
    ];
    pub(super) fn id(self) -> usize {
        80 + self as usize
    }
    fn from_id(id: usize) -> Option<Self> {
        Self::ALL.into_iter().find(|r| r.id() == id)
    }
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Create => "rable_map_create",
            Self::Reserve => "rable_map_try_reserve",
            Self::Put => "rable_map_put",
            Self::SetInsert => "rable_set_insert",
            Self::Get => "rable_map_get",
            Self::Remove => "rable_map_remove",
            Self::Drop => "rable_map_drop",
        }
    }
    pub(super) fn signature(self, set: bool) -> Option<Signature> {
        use Word::*;
        let (params, result) = match self {
            Self::Create => (vec![], HeapCreateHandle),
            Self::Reserve => (vec![HeapHandle, U64], HeapReserveStatus),
            Self::Put if !set => (vec![HeapHandle, U64, U64], HeapMapPutPair),
            Self::SetInsert if set => (vec![HeapHandle, U64], HeapSetInsertPair),
            Self::Get | Self::Remove => (
                vec![HeapHandle, U64],
                if set {
                    HeapSetPresencePair
                } else {
                    HeapMapLookupPair
                },
            ),
            Self::Drop => (vec![HeapHandle], HeapDropStatus),
            _ => return None,
        };
        Some(Signature { params, result })
    }
}

/// Separate borrowed cursor wire catalog. The sole output pointer is the
/// source-owned adjacent two-word Next result bank, never an arbitrary pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum HeapIteratorImport {
    Begin,
    Next,
    End,
}
impl HeapIteratorImport {
    pub(super) const ALL: [Self; 3] = [Self::Begin, Self::Next, Self::End];
    pub(super) fn id(self) -> usize {
        87 + self as usize
    }
    fn from_id(id: usize) -> Option<Self> {
        Self::ALL.into_iter().find(|r| r.id() == id)
    }
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Begin => "rable_map_iter_begin",
            Self::Next => "rable_map_iter_next",
            Self::End => "rable_map_iter_end",
        }
    }
    pub(super) fn signature(self) -> Signature {
        use Word::*;
        let (params, result) = match self {
            Self::Begin => (vec![HeapHandle], HeapCursorToken),
            Self::Next => (
                vec![HeapCursorToken, HeapCursorOutputPair],
                HeapCursorPresence,
            ),
            Self::End => (vec![HeapCursorToken], HeapCursorEndStatus),
        };
        Signature { params, result }
    }
}
fn iterator_wire(id: usize) -> Option<Signature> {
    if let Some(rt) = HeapIteratorImport::from_id(id) {
        Some(rt.signature())
    } else {
        HeapRuntimeImport::from_id(id)?.signature(false)
    }
}
/// Disjoint fixed catalog; original runtime names are obtained only from the
/// retained source-bound implicit ABI. Typed graphs and heap flavors cannot
/// interpret these IDs. The runtime wire result is not a source scalar.
#[cfg(any(
    test,
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model"
))]
pub(super) const IMPLICIT_RUNTIMES: [super::implicit_byte_owner::Runtime; 11] = {
    use super::implicit_byte_owner::Runtime::*;
    [
        New,
        Grow,
        Push,
        Read,
        Len,
        Cap,
        Release,
        Utf8,
        Append,
        ReadStdin,
        WriteStdout,
    ]
};
#[cfg(any(
    test,
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model"
))]
pub(super) fn implicit_id(r: super::implicit_byte_owner::Runtime) -> usize {
    90 + r as usize
}
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
pub(super) const IMPLICIT_FILE_RUNTIMES: [super::implicit_file_owner::FileRuntime; 4] = {
    use super::implicit_file_owner::FileRuntime::*;
    [PathValid, OpenReadonly, ReadInto, Close]
};
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
pub(super) fn implicit_file_id(r: super::implicit_file_owner::FileRuntime) -> usize {
    110 + r as usize
}
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
fn implicit_file_runtime(id: usize) -> Option<super::implicit_file_owner::FileRuntime> {
    IMPLICIT_FILE_RUNTIMES
        .into_iter()
        .find(|r| implicit_file_id(*r) == id)
}
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
pub(super) fn implicit_file_signature(r: super::implicit_file_owner::FileRuntime) -> Signature {
    use super::implicit_file_owner::Wire;
    fn word(w: Wire) -> Word {
        match w {
            Wire::PathOwner => Word::FilePathOwner,
            Wire::FileToken => Word::FileToken,
            Wire::ByteOwner => Word::FileByteOwner,
            Wire::OneByteRequest => Word::FileOneByteRequest,
            Wire::Validity => Word::FileValidity,
            Wire::TaggedTokenOrOpenError => Word::FileTaggedTokenOrOpenError,
            Wire::CountOrHostError => Word::FileCountOrHostError,
            Wire::CloseStatus => Word::FileCloseStatus,
        }
    }
    let (_, args, ret) = r.signature();
    Signature {
        params: args.iter().copied().map(word).collect(),
        result: word(ret),
    }
}
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
fn implicit_file_import(i: &Import) -> bool {
    if let Some(r) = implicit_file_runtime(i.id) {
        return implicit_file_signature(r) == i.signature;
    }
    implicit_runtime(i.id).is_some_and(|r| {
        use super::implicit_byte_owner::Runtime;
        !matches!(r, Runtime::ReadStdin | Runtime::WriteStdout)
            && implicit_signature(r) == i.signature
    })
}
/// Distinct original repeated bulk stdin ABI, not scalar stdin or File read.
#[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
pub(super) const IMPLICIT_BULK_READ_ID: usize = 101;
#[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
pub(super) fn implicit_bulk_read_signature() -> Signature {
    Signature {
        params: vec![Word::ImplicitHandle, Word::BulkStreamRemaining],
        result: Word::BulkStreamCountOrError,
    }
}
#[cfg(any(
    test,
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model"
))]
fn implicit_runtime(id: usize) -> Option<super::implicit_byte_owner::Runtime> {
    IMPLICIT_RUNTIMES
        .into_iter()
        .find(|r| implicit_id(*r) == id)
}
#[cfg(any(
    test,
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model"
))]
pub(super) fn implicit_signature(r: super::implicit_byte_owner::Runtime) -> Signature {
    use super::implicit_byte_owner::Wire;
    fn word(w: Wire) -> Word {
        match w {
            Wire::Capacity => Word::ImplicitCapacity,
            Wire::Handle => Word::ImplicitHandle,
            Wire::Byte => Word::ImplicitByte,
            Wire::Index => Word::ImplicitIndex,
            Wire::Count => Word::ImplicitCount,
            Wire::Start => Word::ImplicitStart,
            Wire::HandleOrDenial => Word::ImplicitHandleOrDenial,
            Wire::Status => Word::ImplicitStatus,
            Wire::ByteOrError => Word::ImplicitByteOrError,
            Wire::CountOrError => Word::ImplicitCountOrError,
            Wire::BoolOrError => Word::ImplicitBoolOrError,
            Wire::StdinResponse => Word::ImplicitStdinResponse,
            Wire::WriteResponse => Word::ImplicitWriteResponse,
        }
    }
    let (_, params, result) = r.signature();
    Signature {
        params: params.iter().copied().map(word).collect(),
        result: word(result),
    }
}

pub(super) const CHECKED_COMPANION_IMPORT: usize = 56;
// Disjoint from all existing base resource and companion imports. Only the
// sealed typed Mutation flavor can use this fixed existing runtime helper.
pub(super) const TYPED_TRUNCATE_TAIL_IMPORT: usize = 72;
pub(super) const TYPED_TRUNCATE_TAIL_NAME: &str = "rable_buffer_truncate_tail";
// 72 remains the existing mutation truncate import. Keep these profiles
// disjoint from that role and later heap/nested catalogs.
pub(super) const TYPED_UTF8_IMPORT: usize = 74;
pub(super) const TYPED_APPEND_IMPORT: usize = 75;
pub(super) const TYPED_UTF8_NAME: &str = "rable_buffer_utf8_valid";
pub(super) const TYPED_APPEND_NAME: &str = "rable_buffer_append_from";
/// Original terminator site (no operation ID), admitted only for UTF8 call.
pub(super) const TYPED_TERMINATOR_SITE: usize = usize::MAX;
pub(super) fn typed_utf8_signature() -> Signature {
    Signature {
        params: vec![Word::BufferHandle],
        result: Word::Bool,
    }
}
pub(super) fn typed_append_signature() -> Signature {
    Signature {
        params: vec![Word::BufferHandle, Word::BufferHandle, Word::U64, Word::U64],
        result: Word::StatusOrError,
    }
}
pub(super) fn typed_truncate_tail_signature() -> Signature {
    Signature {
        params: vec![Word::BufferHandle, Word::U64, Word::U64],
        result: Word::StatusOrError,
    }
}
// Exact fixed nested canonical pure globals 0 and 2, disjoint from original
// resource source IDs and the existing buffer runtime IDs 64..72.
pub(super) const NESTED_COMPANION_BASE: usize = 128;
pub(super) const NESTED_WRAPPER_SCORE: usize = 62;
pub(super) const NESTED_WRAPPER_INVERT: usize = 63;
pub(super) fn nested_companion_import(global: usize) -> Result<usize, String> {
    match global {
        0 | 2 => Ok(NESTED_COMPANION_BASE + global),
        _ => Err("O0 fixed nested unknown ordinary source-global root".into()),
    }
}
pub(super) const STDIO_READ_IMPORT: usize = 57;
pub(super) const STDIO_WRITE_IMPORT: usize = 58;

pub(super) fn line_report_import(id: usize) -> Option<(&'static str, Signature)> {
    if id == CHECKED_COMPANION_IMPORT {
        return Some((
            "rable_entry_scalar",
            Signature {
                params: vec![
                    Word::U64,
                    Word::U64,
                    Word::U64,
                    Word::U8,
                    Word::U8,
                    Word::Bool,
                ],
                result: Word::U64,
            },
        ));
    }
    if matches!(id, STDIO_READ_IMPORT | STDIO_WRITE_IMPORT) {
        return byte_stdio_import(id);
    }
    None
}
pub(super) fn line_exit_import(id: usize) -> Option<(&'static str, Signature)> {
    if id == CHECKED_COMPANION_IMPORT {
        return Some((
            "rable_entry_scalar",
            Signature {
                params: vec![Word::U64, Word::U64, Word::U64, Word::U8, Word::Bool],
                result: Word::U64,
            },
        ));
    }
    if id == STDIO_READ_IMPORT {
        return byte_stdio_import(id);
    }
    None
}
pub(super) fn byte_stdio_import(id: usize) -> Option<(&'static str, Signature)> {
    let (name, params, result) = match id {
        CHECKED_COMPANION_IMPORT => ("rable_entry_scalar", vec![Word::U8], Word::U8),
        STDIO_READ_IMPORT => ("rable_io_read_byte", vec![], Word::ByteOrError),
        STDIO_WRITE_IMPORT => ("rable_io_write_byte", vec![Word::U8], Word::StatusOrError),
        _ => return None,
    };
    Some((name, Signature { params, result }))
}

/// The exact source declaration ID plus its bound machine extent. A producer
/// must derive this from original verified MIR, not user-supplied names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Definition {
    pub(super) id: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) signature: Signature,
    pub(super) export: bool,
}
/// A typed companion identity which the enclosing proof-owned catalog allows
/// this object to call. It is not a resolved address. Every declared import
/// must actually occur in a relocation and only these undefined records are
/// permitted; final linking must separately match actual companion exports.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Import {
    pub(super) id: usize,
    pub(super) signature: Signature,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CallSite {
    pub(super) caller: usize,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) callee: usize,
    pub(super) opcode_offset: usize,
    pub(super) next_offset: usize,
    pub(super) signature: Signature,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Flavor {
    /// Existing closed freestanding shape: one fixed `rable_entry` export,
    /// no imports and only direct calls to defined local functions.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    Closed {
        entry_id: usize,
    },
    /// Explicit internal companion part, no process entry. Exports/imports
    /// use only canonical ID-derived companion names, not arbitrary strings.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    Companion,
    /// Original checked wrapper, status in RAX, declared scalar value in RDX;
    /// local body has the same source signature with only RAX as result.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    CheckedScalar {
        wrapper_id: usize,
        source_id: usize,
        global_id: Option<usize>,
    },
    /// First source-bound resource caller, one rable_main, exact reserved
    /// base-runtime or checked-companion imports. No arbitrary symbol names.
    /// One checked wrapper and its original verified ordinary call closure.
    /// All definitions local except the existing checked scalar export.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    CheckedScalarClosure {
        wrapper_id: usize,
        source_id: usize,
    },
    /// Original bounded line-exit caller: seventeen fixed reads and two checked scalar calls.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    LineExitMain {
        entry_id: usize,
    },
    /// Selected original report Copy closure. Only the private hidden result
    /// transport differs from the checked scalar export; source nominal
    /// shapes remain owned by the retained verified closure.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    CheckedCopyClosure {
        wrapper_id: usize,
        source_id: usize,
    },
    /// Original bounded line report: same fixed read framing, four ordered
    /// inspected fields, and at most sixteen single-byte writes.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    LineReportMain {
        entry_id: usize,
    },
    /// Original byte-stdio entry, exactly one Read, checked Callback and Write.
    /// Checked callback also returns full status in RAX, independently bound by caller.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    ByteStdioMain {
        entry_id: usize,
    },
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    RuntimeMain {
        entry_id: usize,
    },
    /// Original bounded resource graph source IDs 0..64 and disjoint fixed
    /// runtime import IDs 64..72. Only root exported, helpers local.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    ResourceGraph {
        entry_id: usize,
    },
    /// Original packed Vector graph. Same fixed symbols, owner-only helpers.
    /// Repeated runtime calls in a source op are distinguished by exact E8
    /// offset; lane/ordinal authority belongs to the sealed typed adapter.
    TypedVectorGraph {
        entry_id: usize,
    },
    /// Original packed mutation graph, separate typed exit sidecar and fixed
    /// write/truncate helper imports, never a Vector admission.
    TypedMutationGraph {
        entry_id: usize,
    },
    /// First exact nested mixed source: three resource function definitions,
    /// fixed runtime imports and two distinct checked pure roots.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    NestedMixedGraph,
    /// First exact nested ordinary union: two selected source bodies and
    /// two checked wrappers, global identities 0 and 2, no imports.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    NestedCheckedScalar,
    /// A single original narrow heap Map or distinct Set caller.
    #[cfg(any(test, feature = "own-o0-original-byte-model"))]
    ImplicitByteOwner {
        entry_id: usize,
    },
    #[cfg(any(test, feature = "own-o0-scalar-stream-model"))]
    ImplicitStreamLoop {
        entry_id: usize,
    },
    #[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
    ImplicitBulkStream {
        entry_id: usize,
    },
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    ImplicitFileOwner {
        entry_id: usize,
    },
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared exact relocation validator retains test-only flavor constructors"
        )
    )]
    HeapIterator {
        entry_id: usize,
    },
    HeapAssociative {
        entry_id: usize,
        set: bool,
    },
    /// Four independently admitted Text/loan source profiles. Hidden loan
    /// token returns are distinct from source Unit and owner-result words.
    TypedTextGraph {
        entry_id: usize,
    },
    TypedTextAppendGraph {
        entry_id: usize,
    },
    TypedScopedLoanGraph {
        entry_id: usize,
    },
    TypedScopedPairGraph {
        entry_id: usize,
    },
    /// Original tiered/typed Map only. Typed owner kinds remain in caller proof metadata; runtime imports use the unchanged full-word wire ABI.
    HeapWideMap {
        entry_id: usize,
        typed: bool,
        slots: u64,
    },
}
impl Flavor {
    fn implicit_byte_owner(self) -> bool {
        #[cfg(any(test, feature = "own-o0-original-byte-model"))]
        {
            matches!(self, Self::ImplicitByteOwner { .. })
        }
        #[cfg(not(any(test, feature = "own-o0-original-byte-model")))]
        {
            false
        }
    }
    fn implicit_ranked_stream(self) -> bool {
        #[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
        {
            matches!(
                self,
                Self::ImplicitStreamLoop { .. } | Self::ImplicitBulkStream { .. }
            )
        }
        #[cfg(all(
            not(any(test, feature = "own-o0-bulk-stream-object")),
            feature = "own-o0-scalar-stream-model"
        ))]
        {
            matches!(self, Self::ImplicitStreamLoop { .. })
        }
        #[cfg(not(any(test, feature = "own-o0-scalar-stream-model")))]
        {
            false
        }
    }
    fn implicit_file_owner(self) -> bool {
        #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
        {
            matches!(self, Self::ImplicitFileOwner { .. })
        }
        #[cfg(not(any(test, feature = "own-o0-file-buffer-model")))]
        {
            false
        }
    }
    fn text_loan(self) -> bool {
        matches!(
            self,
            Self::TypedTextGraph { .. }
                | Self::TypedTextAppendGraph { .. }
                | Self::TypedScopedLoanGraph { .. }
                | Self::TypedScopedPairGraph { .. }
        )
    }
    fn repeated_typed_runtime(self) -> bool {
        self.text_loan()
            || matches!(
                self,
                Self::TypedVectorGraph { .. } | Self::TypedMutationGraph { .. }
            )
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct RelocText<'a> {
    pub(super) text: &'a [u8],
    pub(super) definitions: &'a [Definition],
    pub(super) imports: &'a [Import],
    pub(super) calls: &'a [CallSite],
    pub(super) flavor: Flavor,
}

/// ELF symbols do not encode source parameter/result types. Retain the
/// exact typed input catalog alongside the bytes so a future proof-owned
/// route can reject even a coherent metadata substitution that would
/// otherwise serialize to the same ELF. This is data-only binding, not
/// original source proof or executable authority.
#[derive(Debug)]
pub(super) struct RelocObject {
    text: Vec<u8>,
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    flavor: Flavor,
    bytes: Vec<u8>,
}
impl RelocObject {
    pub(super) fn new(input: RelocText<'_>) -> Result<Self, String> {
        let bytes = encode(input)?;
        let candidate = Self {
            text: input.text.to_vec(),
            definitions: input.definitions.to_vec(),
            imports: input.imports.to_vec(),
            calls: input.calls.to_vec(),
            flavor: input.flavor,
            bytes,
        };
        candidate.check_binding(input)?;
        Ok(candidate)
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn check_binding(&self, input: RelocText<'_>) -> Result<(), String> {
        let original = RelocText {
            text: &self.text,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: self.flavor,
        };
        if original != input {
            return Err("O0 reloc object exact original typed catalog differs".into());
        }
        validate(&self.bytes, original)
    }
}

fn bounds(input: RelocText<'_>) -> Result<(), String> {
    let catalog_limit = match input.flavor {
        flavor if flavor.implicit_file_owner() => 114,
        #[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
        Flavor::ImplicitBulkStream { .. } => 102,
        #[cfg(any(test, feature = "own-o0-scalar-stream-model"))]
        Flavor::ImplicitStreamLoop { .. } => 101,
        flavor if flavor.implicit_byte_owner() => 101,
        flavor if flavor.text_loan() => 76,
        Flavor::HeapIterator { .. } => 90,
        Flavor::HeapAssociative { .. } | Flavor::HeapWideMap { .. } => 87,
        Flavor::TypedMutationGraph { .. } => 73,
        Flavor::ResourceGraph { .. } | Flavor::TypedVectorGraph { .. } => 72,
        Flavor::NestedMixedGraph => NESTED_COMPANION_BASE + 3,
        _ => ID_LIMIT,
    };
    if !(1..=TEXT_LIMIT).contains(&input.text.len())
        || !(1..=ID_LIMIT).contains(&input.definitions.len())
        || input
            .definitions
            .len()
            .checked_add(input.imports.len())
            .is_none_or(|n| n > catalog_limit)
        || input.calls.len()
            > if input.flavor.implicit_byte_owner() || input.flavor.implicit_file_owner() {
                4 * 4096 + 256
            } else {
                CALL_LIMIT
            }
    {
        return Err("O0 reloc object text/declaration/call extent exceeds bound".into());
    }
    let mut defs = BTreeMap::new();
    let mut offset = 0;
    for d in input.definitions {
        d.signature.check()?;
        if d.id >= ID_LIMIT
            || defs.insert(d.id, d).is_some()
            || d.start != offset
            || d.end <= d.start
            || d.end > input.text.len()
        {
            return Err("O0 reloc object exact definition partition/identity differs".into());
        }
        offset = d.end;
    }
    if offset != input.text.len() {
        return Err("O0 reloc object unowned text extent".into());
    }
    let mut imports = BTreeMap::new();
    for i in input.imports {
        i.signature.check()?;
        if i.id >= catalog_limit || defs.contains_key(&i.id) || imports.insert(i.id, i).is_some() {
            return Err("O0 reloc object duplicate or ambiguous import identity".into());
        }
    }
    if !matches!(input.flavor, Flavor::CheckedCopyClosure { .. })
        && input
            .definitions
            .iter()
            .map(|d| &d.signature)
            .chain(input.imports.iter().map(|i| &i.signature))
            .any(|s| {
                s.params
                    .iter()
                    .chain([&s.result])
                    .any(|w| matches!(w, Word::HiddenResultSlot | Word::HiddenResultSentinel))
            })
    {
        return Err("O0 hidden result wire outside exact checked Copy closure".into());
    }
    let exports = input
        .definitions
        .iter()
        .filter(|d| d.export)
        .collect::<Vec<_>>();
    if matches!(input.flavor, Flavor::Closed { .. } | Flavor::Companion)
        && input
            .definitions
            .iter()
            .map(|d| &d.signature)
            .chain(input.imports.iter().map(|i| &i.signature))
            .any(|s| !s.legacy())
    {
        return Err("O0 legacy relocation signature outside u64/bool register ABI".into());
    }
    match input.flavor {
        Flavor::NestedMixedGraph => {
            use Word::*;
            let roles = [
                (4, vec![], U64, true),
                (1, vec![TakeOwner], OwnedResult, false),
                (3, vec![SharedLoan], U64, false),
            ];
            if input.definitions.len() != roles.len()
                || input
                    .definitions
                    .iter()
                    .zip(roles)
                    .any(|(d, (id, params, result, export))| {
                        d.id != id
                            || d.export != export
                            || d.signature != Signature { params, result }
                    })
            {
                return Err("O0 exact fixed nested resource declarations differ".into());
            }
            let expected = [
                RuntimeImport::New,
                RuntimeImport::Cap,
                RuntimeImport::Grow,
                RuntimeImport::Push,
                RuntimeImport::Len,
                RuntimeImport::Release,
            ]
            .into_iter()
            .map(|r| (r.graph_id(), r.signature()))
            .chain([
                (
                    nested_companion_import(0)?,
                    Signature {
                        params: vec![U64],
                        result: U64,
                    },
                ),
                (
                    nested_companion_import(2)?,
                    Signature {
                        params: vec![Bool],
                        result: Bool,
                    },
                ),
            ])
            .collect::<BTreeMap<_, _>>();
            if imports.len() != expected.len()
                || imports
                    .iter()
                    .any(|(id, import)| expected.get(id) != Some(&import.signature))
            {
                return Err("O0 exact fixed nested runtime/ordinary imports differ".into());
            }
        }
        Flavor::NestedCheckedScalar => {
            use Word::*;
            let roles = [
                (NESTED_WRAPPER_SCORE, U64, true),
                (0, U64, false),
                (NESTED_WRAPPER_INVERT, Bool, true),
                (1, Bool, false),
            ];
            if !imports.is_empty()
                || input.definitions.len() != roles.len()
                || input
                    .definitions
                    .iter()
                    .zip(roles)
                    .any(|(d, (id, ty, export))| {
                        d.id != id
                            || d.export != export
                            || d.signature
                                != Signature {
                                    params: vec![ty],
                                    result: ty,
                                }
                    })
                || input.calls.len() != 2
            {
                return Err("O0 exact fixed nested ordinary wrapper/source catalog differs".into());
            }
            for (wrapper, source) in [(NESTED_WRAPPER_SCORE, 0), (NESTED_WRAPPER_INVERT, 1)] {
                if input
                    .calls
                    .iter()
                    .filter(|c| {
                        c.caller == wrapper
                            && c.callee == source
                            && c.block == 0
                            && c.statement == 0
                    })
                    .count()
                    != 1
                {
                    return Err("O0 exact nested wrapper call differs".into());
                }
            }
        }
        Flavor::TypedTextGraph { entry_id }
        | Flavor::TypedTextAppendGraph { entry_id }
        | Flavor::TypedScopedLoanGraph { entry_id }
        | Flavor::TypedScopedPairGraph { entry_id } => {
            let text = matches!(
                input.flavor,
                Flavor::TypedTextGraph { .. } | Flavor::TypedTextAppendGraph { .. }
            );
            let append = matches!(input.flavor, Flavor::TypedTextAppendGraph { .. });
            let single = matches!(input.flavor, Flavor::TypedScopedLoanGraph { .. });
            if exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || exports[0].signature.result != Word::U8
                || input.definitions[0].id != entry_id
                || imports.is_empty()
            {
                return Err("O0 fixed typed Text/loan entry catalog differs".into());
            }
            for d in input.definitions.iter().filter(|d| d.id != entry_id) {
                let valid = match d.signature.result {
                    Word::TypedOwnerResult { owner, transfer } if text && owner.shape < 64 => {
                        if transfer {
                            d.signature.params == [Word::TypedOwnerTake(owner)]
                        } else {
                            d.signature.params.is_empty()
                        }
                    }
                    Word::TypedLoanToken(l) if single && l.shape < 64 => {
                        d.signature.params == [Word::TypedLoan(l)]
                    }
                    Word::TypedLoanPair(a, b)
                        if !text && !single && a.shape < 64 && b.shape < 64 =>
                    {
                        d.signature.params == [Word::TypedLoan(a), Word::TypedLoan(b)]
                    }
                    _ => false,
                };
                if !valid {
                    return Err(
                        "O0 exact typed Text/loan helper source and hidden return ABI differs"
                            .into(),
                    );
                }
            }
            for i in input.imports {
                let valid = if i.id == TYPED_UTF8_IMPORT {
                    text && i.signature == typed_utf8_signature()
                } else if i.id == TYPED_APPEND_IMPORT {
                    append && i.signature == typed_append_signature()
                } else {
                    RuntimeImport::from_graph_id(i.id)
                        .is_some_and(|r| r != RuntimeImport::Write && r.signature() == i.signature)
                };
                if !valid {
                    return Err("O0 exact typed Text/loan fixed runtime import differs".into());
                }
            }
            if append && !imports.contains_key(&TYPED_APPEND_IMPORT) {
                return Err("O0 typed TextAppend graph missing its fixed append import".into());
            }
        }
        Flavor::ResourceGraph { entry_id }
        | Flavor::TypedVectorGraph { entry_id }
        | Flavor::TypedMutationGraph { entry_id } => {
            if exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || exports[0].signature.result != Word::U8
                || input.definitions[0].id != entry_id
                || imports.is_empty()
            {
                return Err("O0 bounded resource graph entry/import catalog differs".into());
            }
            for d in input.definitions {
                if matches!(
                    input.flavor,
                    Flavor::TypedVectorGraph { .. } | Flavor::TypedMutationGraph { .. }
                ) && d.id != entry_id
                    && (d.signature.result != Word::OwnedResult
                        || !matches!(d.signature.params.as_slice(), [] | [Word::TakeOwner]))
                {
                    return Err("O0 typed Vector owner-only source helper ABI differs".into());
                }
                if d.signature.params.len() > 2
                    || d.signature.params.iter().any(|w| {
                        !matches!(
                            w,
                            Word::U8
                                | Word::U64
                                | Word::Bool
                                | Word::TakeOwner
                                | Word::SharedLoan
                                | Word::ExclusiveLoan
                        )
                    })
                    || !matches!(
                        d.signature.result,
                        Word::U8 | Word::U64 | Word::Bool | Word::OwnedResult | Word::UnitResult
                    )
                {
                    return Err("O0 resource graph source role signature differs".into());
                }
            }
            for i in input.imports {
                let mutation = matches!(input.flavor, Flavor::TypedMutationGraph { .. });
                if mutation && i.id == TYPED_TRUNCATE_TAIL_IMPORT {
                    if i.signature != typed_truncate_tail_signature() {
                        return Err("O0 fixed typed truncate signature differs".into());
                    }
                    continue;
                }
                let runtime = RuntimeImport::from_graph_id(i.id)
                    .ok_or("O0 unknown resource graph runtime import")?;
                if (!mutation && runtime == RuntimeImport::Write)
                    || i.signature != runtime.signature()
                {
                    return Err("O0 resource graph fixed runtime role ABI differs".into());
                }
            }
        }
        Flavor::HeapWideMap {
            entry_id,
            typed,
            slots,
        } => {
            let sites = if slots == 4096 { 16 } else { 64 };
            if entry_id != 0
                || !matches!(slots, 8 | 16 | 64 | 256 | 4096)
                || typed && slots != 8
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || !(exports[0].signature.result == Word::U64
                    || typed
                        && matches!(
                            exports[0].signature.result,
                            Word::Bool | Word::U8 | Word::I16
                        ))
                || imports.is_empty()
                || input.calls.len() > sites
            {
                return Err("O0 fixed tiered/typed Map entry/import extent differs".into());
            }
            for i in input.imports {
                let runtime = HeapRuntimeImport::from_id(i.id)
                    .ok_or("O0 unknown tiered Map runtime import")?;
                if runtime.signature(false).as_ref() != Some(&i.signature) {
                    return Err("O0 tiered Map exact wire signature differs".into());
                }
            }
            if input.calls.iter().any(|c| {
                c.caller != entry_id
                    || c.block != 0
                    || c.statement >= sites
                    || !imports.contains_key(&c.callee)
            }) {
                return Err(
                    "O0 tiered Map caller must use exact linear source runtime sites".into(),
                );
            }
        }
        Flavor::HeapIterator { entry_id } => {
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || !matches!(
                    exports[0].signature.result,
                    Word::U8 | Word::U64 | Word::Bool | Word::I16
                )
                || imports.is_empty()
                || input.calls.len() > 64
                || HeapIteratorImport::ALL
                    .iter()
                    .any(|r| !imports.contains_key(&r.id()))
                || input
                    .imports
                    .iter()
                    .any(|i| iterator_wire(i.id).as_ref() != Some(&i.signature))
                || input.calls.iter().any(|c| {
                    c.caller != entry_id
                        || c.block != 0
                        || c.statement >= 64
                        || !imports.contains_key(&c.callee)
                })
            {
                return Err("O0 fixed borrowed iterator entry/import/site geometry differs".into());
            }
        }
        #[cfg(any(test, feature = "own-o0-scalar-stream-model"))]
        Flavor::ImplicitStreamLoop { entry_id } => {
            use super::implicit_byte_owner::Runtime;
            let roles = [
                Runtime::New,
                Runtime::Grow,
                Runtime::Push,
                Runtime::Len,
                Runtime::Cap,
                Runtime::Release,
                Runtime::ReadStdin,
            ];
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || exports[0].signature.result != Word::U64
                || imports.len() != roles.len()
                || roles.iter().any(|&r| {
                    imports
                        .get(&implicit_id(r))
                        .is_none_or(|i| i.signature != implicit_signature(r))
                })
                || input
                    .calls
                    .iter()
                    .any(|c| c.caller != entry_id || !imports.contains_key(&c.callee))
                || input
                    .calls
                    .iter()
                    .filter(|c| {
                        c.callee == implicit_id(Runtime::ReadStdin)
                            && (c.block, c.statement) == (3, 0)
                    })
                    .count()
                    != 1
                || input
                    .calls
                    .iter()
                    .filter(|c| c.callee == implicit_id(Runtime::ReadStdin))
                    .count()
                    != 1
                || input
                    .calls
                    .iter()
                    .filter(|c| {
                        c.callee == implicit_id(Runtime::Push) && (c.block, c.statement) == (4, 0)
                    })
                    .count()
                    != 1
                || input
                    .calls
                    .iter()
                    .filter(|c| c.callee == implicit_id(Runtime::Push))
                    .count()
                    != 1
            {
                return Err("O0 fixed implicit StreamLoop source/runtime ABI differs".into());
            }
        }
        #[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
        Flavor::ImplicitBulkStream { entry_id } => {
            use super::implicit_byte_owner::Runtime;
            let roles = [
                Runtime::New,
                Runtime::Grow,
                Runtime::Len,
                Runtime::Cap,
                Runtime::Release,
            ];
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || exports[0].signature.result != Word::U64
                || imports.len() != roles.len() + 1
                || roles.iter().any(|&r| {
                    imports
                        .get(&implicit_id(r))
                        .is_none_or(|i| i.signature != implicit_signature(r))
                })
                || imports
                    .get(&IMPLICIT_BULK_READ_ID)
                    .is_none_or(|i| i.signature != implicit_bulk_read_signature())
                || input
                    .calls
                    .iter()
                    .any(|c| c.caller != entry_id || !imports.contains_key(&c.callee))
                || input
                    .calls
                    .iter()
                    .filter(|c| c.callee == IMPLICIT_BULK_READ_ID)
                    .count()
                    != 1
                || input
                    .calls
                    .iter()
                    .filter(|c| {
                        c.callee == IMPLICIT_BULK_READ_ID && (c.block, c.statement) == (3, 1)
                    })
                    .count()
                    != 1
            {
                return Err("O0 fixed implicit BulkStream source/runtime ABI differs".into());
            }
        }
        #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
        Flavor::ImplicitFileOwner { entry_id } => {
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || !matches!(
                    exports[0].signature.result,
                    Word::UnitResult | Word::U8 | Word::U64 | Word::Bool
                )
                || !imports.contains_key(&implicit_file_id(
                    super::implicit_file_owner::FileRuntime::OpenReadonly,
                ))
                || input.imports.iter().any(|i| !implicit_file_import(i))
                || input
                    .calls
                    .iter()
                    .any(|c| c.caller != entry_id || !imports.contains_key(&c.callee))
            {
                return Err("O0 fixed implicit File source/runtime ABI differs".into());
            }
        }
        #[cfg(any(test, feature = "own-o0-original-byte-model"))]
        Flavor::ImplicitByteOwner { entry_id } => {
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || !matches!(
                    exports[0].signature.result,
                    Word::UnitResult | Word::U8 | Word::U64 | Word::Bool
                )
                || input.imports.iter().any(|i| {
                    implicit_runtime(i.id).is_none_or(|r| implicit_signature(r) != i.signature)
                })
                || input
                    .calls
                    .iter()
                    .any(|c| c.caller != entry_id || !imports.contains_key(&c.callee))
            {
                return Err("O0 fixed implicit byte owner source/runtime ABI differs".into());
            }
        }
        Flavor::HeapAssociative { entry_id, set } => {
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || !(exports[0].signature.result == Word::U64
                    || set && exports[0].signature.result == Word::Bool)
                || imports.is_empty()
                || input.calls.len() > 64
            {
                return Err("O0 fixed heap caller entry/import extent differs".into());
            }
            for i in input.imports {
                let runtime =
                    HeapRuntimeImport::from_id(i.id).ok_or("O0 unknown heap runtime import")?;
                if runtime.signature(set).as_ref() != Some(&i.signature) {
                    return Err("O0 heap Map/Set exact wire signature differs".into());
                }
            }
            if input.calls.iter().any(|c| {
                c.caller != entry_id
                    || c.block != 0
                    || c.statement >= 64
                    || !imports.contains_key(&c.callee)
            }) {
                return Err("O0 heap caller must use exact linear source runtime sites".into());
            }
        }
        Flavor::CheckedScalarClosure {
            wrapper_id,
            source_id,
        }
        | Flavor::CheckedCopyClosure {
            wrapper_id,
            source_id,
        } => {
            let copy = matches!(input.flavor, Flavor::CheckedCopyClosure { .. });
            let root = defs
                .get(&source_id)
                .ok_or("O0 checked closure original selected source absent")?;
            if wrapper_id != 63
                || source_id >= 63
                || !imports.is_empty()
                || input.definitions.len() < 2
                || exports.len() != 1
                || exports[0].id != wrapper_id
                || input.definitions[0].id != wrapper_id
                || input.definitions[1].id != source_id
                || root.signature != exports[0].signature
                || !root.signature.scalar()
                || input.definitions.iter().any(|d| {
                    if copy {
                        d.signature.params.len() > 6 || !d.signature.checked_copy()
                    } else {
                        !d.signature.scalar()
                    }
                })
                || copy
                    && (root.signature
                        != line_report_import(CHECKED_COMPANION_IMPORT)
                            .expect("fixed report ABI")
                            .1
                        || !input
                            .definitions
                            .iter()
                            .any(|d| d.signature.result == Word::HiddenResultSentinel))
                || input.calls.iter().any(|c| c.callee == wrapper_id)
            {
                return Err("O0 checked closure wrapper/source catalog differs".into());
            }
            let wrapper_calls = input
                .calls
                .iter()
                .filter(|c| c.caller == wrapper_id)
                .collect::<Vec<_>>();
            if wrapper_calls.len() != 1
                || wrapper_calls[0].callee != source_id
                || wrapper_calls[0].block != 0
                || wrapper_calls[0].statement != 0
            {
                return Err("O0 checked closure exact wrapper call differs".into());
            }
        }
        Flavor::CheckedScalar {
            wrapper_id,
            source_id,
            global_id,
        } => {
            if wrapper_id != 63
                || source_id >= 63
                || global_id.is_some_and(|id| id >= 64)
                || !imports.is_empty()
                || input.definitions.len() != 2
                || exports.len() != 1
                || exports[0].id != wrapper_id
                || input.definitions[0].id != wrapper_id
                || input.definitions[1].id != source_id
                || !exports[0].signature.scalar()
                || input.definitions[1].signature != exports[0].signature
                || input.calls.len() != 1
                || input.calls[0].caller != wrapper_id
                || input.calls[0].callee != source_id
                || input.calls[0].block != 0
                || input.calls[0].statement != 0
            {
                return Err("O0 checked scalar wrapper/source relocation shape differs".into());
            }
        }
        Flavor::LineReportMain { entry_id } => {
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || exports[0].signature.result != Word::U64
                || imports.len() != 3
                || input.calls.len() != 41
            {
                return Err("O0 fixed line report shape differs".into());
            }
            for i in input.imports {
                if line_report_import(i.id).is_none_or(|(_, s)| s != i.signature) {
                    return Err("O0 exact line report import ABI differs".into());
                }
            }
            for (id, count) in [
                (STDIO_READ_IMPORT, 17),
                (CHECKED_COMPANION_IMPORT, 8),
                (STDIO_WRITE_IMPORT, 16),
            ] {
                if input.calls.iter().filter(|c| c.callee == id).count() != count {
                    return Err("O0 exact line report read/query/write catalog differs".into());
                }
            }
        }
        Flavor::LineExitMain { entry_id } => {
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || exports[0].signature.result != Word::U64
                || imports.len() != 2
                || input.calls.len() != 19
            {
                return Err("O0 fixed line exit shape differs".into());
            }
            for i in input.imports {
                if line_exit_import(i.id).is_none_or(|(_, s)| s != i.signature) {
                    return Err("O0 exact line exit import ABI differs".into());
                }
            }
            if input
                .calls
                .iter()
                .filter(|c| c.callee == STDIO_READ_IMPORT)
                .count()
                != 17
                || input
                    .calls
                    .iter()
                    .filter(|c| c.callee == CHECKED_COMPANION_IMPORT)
                    .count()
                    != 2
            {
                return Err("O0 exact line exit read/query/value catalog differs".into());
            }
        }
        Flavor::ByteStdioMain { entry_id } => {
            if entry_id != 0
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || exports[0].signature.result != Word::U8
                || imports.len() != 3
                || input.calls.len() != 3
            {
                return Err("O0 fixed byte stdio caller/import shape differs".into());
            }
            for i in input.imports {
                if byte_stdio_import(i.id).is_none_or(|(_, s)| s != i.signature) {
                    return Err("O0 exact byte stdio import ABI differs".into());
                }
            }
        }
        Flavor::RuntimeMain { entry_id } => {
            if entry_id >= 48
                || input.definitions.len() != 1
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
                || exports[0].signature.result != Word::U64
                || imports.is_empty()
            {
                return Err("O0 resource caller entry/import shape differs".into());
            }
            for i in input.imports {
                if let Some(runtime) = RuntimeImport::from_id(i.id) {
                    if i.signature != runtime.signature() {
                        return Err("O0 exact fixed runtime wire signature differs".into());
                    }
                } else if i.id != CHECKED_COMPANION_IMPORT || !i.signature.scalar() {
                    return Err("O0 unknown private runtime/companion import".into());
                }
            }
        }
        Flavor::Closed { entry_id } => {
            if !imports.is_empty()
                || exports.len() != 1
                || exports[0].id != entry_id
                || !exports[0].signature.params.is_empty()
            {
                return Err("O0 reloc object closed entry/import ABI differs".into());
            }
        }
        Flavor::Companion if !exports.is_empty() => {}
        Flavor::Companion => return Err("O0 reloc object companion has no declared export".into()),
    }
    let mut logical = BTreeSet::new();
    let mut intervals = BTreeSet::new();
    let mut used_imports = BTreeSet::new();
    for c in input.calls {
        c.signature.check()?;
        let caller = defs
            .get(&c.caller)
            .ok_or("O0 reloc object missing caller")?;
        let target = if let Some(d) = defs.get(&c.callee) {
            // Even local direct calls stay as relocations in this envelope;
            // their current section-relative distance must fit the exact form.
            let distance = i64::try_from(d.start)
                .ok()
                .zip(i64::try_from(c.next_offset).ok())
                .and_then(|(start, next)| start.checked_sub(next))
                .and_then(|n| i32::try_from(n).ok());
            if distance.is_none() {
                return Err("O0 reloc object local call exceeds rel32 extent".into());
            }
            &d.signature
        } else if let Some(i) = imports.get(&c.callee) {
            used_imports.insert(i.id);
            &i.signature
        } else {
            return Err(
                "O0 reloc object call target is neither defined nor explicitly imported".into(),
            );
        };
        if target != &c.signature
            || c.block >= 256
            || (c.statement >= 4096
                && !((input.flavor.implicit_byte_owner()
                    || input.flavor.implicit_file_owner()
                    || input.flavor.implicit_ranked_stream())
                    && c.statement == 4096
                    || input.flavor.text_loan()
                        && c.statement == TYPED_TERMINATOR_SITE
                        && c.callee == TYPED_UTF8_IMPORT))
            || (input.flavor.text_loan()
                && c.callee == TYPED_UTF8_IMPORT
                && c.statement != TYPED_TERMINATOR_SITE)
            || !logical.insert((
                c.caller,
                c.block,
                c.statement,
                if matches!(
                    input.flavor,
                    Flavor::RuntimeMain { .. }
                        | Flavor::ResourceGraph { .. }
                        | Flavor::NestedMixedGraph
                ) || input.flavor.implicit_byte_owner()
                    || ((input.flavor.repeated_typed_runtime()
                        || input.flavor.implicit_file_owner()
                        || input.flavor.implicit_ranked_stream())
                        && imports.contains_key(&c.callee))
                {
                    c.callee
                } else {
                    usize::MAX
                },
                if (input.flavor.repeated_typed_runtime()
                    || input.flavor.implicit_byte_owner()
                    || input.flavor.implicit_file_owner()
                    || input.flavor.implicit_ranked_stream())
                    && imports.contains_key(&c.callee)
                {
                    c.opcode_offset
                } else {
                    0
                },
            ))
            || c.opcode_offset < caller.start
            || c.opcode_offset.checked_add(5) != Some(c.next_offset)
            || c.next_offset > caller.end
            || input.text.get(c.opcode_offset..c.next_offset) != Some(&[0xe8, 0, 0, 0, 0])
            || !intervals.insert((c.opcode_offset, c.next_offset))
        {
            return Err(
                "O0 reloc object exact typed source call/opcode/placeholder differs".into(),
            );
        }
    }
    let mut end = 0;
    for (start, next) in intervals {
        if start < end {
            return Err("O0 reloc object overlapping call relocation fields".into());
        }
        end = next;
    }
    if used_imports != imports.keys().copied().collect() {
        return Err("O0 reloc object unused or unexpected imported identity".into());
    }
    Ok(())
}

fn name(id: usize, global: bool, flavor: Flavor) -> String {
    #[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
    if let Flavor::ImplicitBulkStream { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if id == IMPLICIT_BULK_READ_ID {
            return crate::buffer_link::STREAM_READ_FUNCTION.0.into();
        }
        if let Some(r) = implicit_runtime(id) {
            return r.signature().0.into();
        }
    }
    #[cfg(any(test, feature = "own-o0-file-buffer-model"))]
    if let Flavor::ImplicitFileOwner { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if let Some(r) = implicit_file_runtime(id) {
            return r.signature().0.into();
        }
        if let Some(r) = implicit_runtime(id) {
            return r.signature().0.into();
        }
    }
    #[cfg(any(test, feature = "own-o0-original-byte-model"))]
    if let Flavor::ImplicitByteOwner { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if let Some(r) = implicit_runtime(id) {
            return r.signature().0.into();
        }
    }
    #[cfg(any(test, feature = "own-o0-scalar-stream-model"))]
    if let Flavor::ImplicitStreamLoop { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if let Some(r) = implicit_runtime(id) {
            return r.signature().0.into();
        }
    }
    if let Flavor::HeapIterator { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if let Some(runtime) = HeapIteratorImport::from_id(id) {
            return runtime.name().into();
        }
        if let Some(runtime) = HeapRuntimeImport::from_id(id) {
            return runtime.name().into();
        }
    }
    if let Flavor::HeapAssociative { entry_id, .. } | Flavor::HeapWideMap { entry_id, .. } = flavor
    {
        if id == entry_id {
            return "rable_main".into();
        }
        if let Some(runtime) = HeapRuntimeImport::from_id(id) {
            return runtime.name().into();
        }
    }
    if matches!(flavor, Flavor::NestedMixedGraph) {
        if id == 4 {
            return "rable_main".into();
        }
        if let Some(runtime) = RuntimeImport::from_graph_id(id) {
            return runtime.name().into();
        }
        if id == NESTED_COMPANION_BASE || id == NESTED_COMPANION_BASE + 2 {
            return format!("rable_entry_scalar_{}", id - NESTED_COMPANION_BASE);
        }
        return format!("rable_resource_fn_{id}");
    }
    if matches!(flavor, Flavor::NestedCheckedScalar) {
        if id == NESTED_WRAPPER_SCORE {
            return "rable_entry_scalar_0".into();
        }
        if id == NESTED_WRAPPER_INVERT {
            return "rable_entry_scalar_2".into();
        }
    }
    if let Flavor::CheckedScalarClosure { wrapper_id, .. }
    | Flavor::CheckedCopyClosure { wrapper_id, .. } = flavor
        && id == wrapper_id
    {
        return "rable_entry_scalar".into();
    }
    if let Flavor::ResourceGraph { entry_id }
    | Flavor::TypedVectorGraph { entry_id }
    | Flavor::TypedMutationGraph { entry_id }
    | Flavor::TypedTextGraph { entry_id }
    | Flavor::TypedTextAppendGraph { entry_id }
    | Flavor::TypedScopedLoanGraph { entry_id }
    | Flavor::TypedScopedPairGraph { entry_id } = flavor
    {
        if id == entry_id {
            return "rable_main".into();
        }
        if flavor.text_loan() && id == TYPED_UTF8_IMPORT {
            return TYPED_UTF8_NAME.into();
        }
        if flavor.text_loan() && id == TYPED_APPEND_IMPORT {
            return TYPED_APPEND_NAME.into();
        }
        if matches!(flavor, Flavor::TypedMutationGraph { .. }) && id == TYPED_TRUNCATE_TAIL_IMPORT {
            return TYPED_TRUNCATE_TAIL_NAME.into();
        }
        if let Some(runtime) = RuntimeImport::from_graph_id(id) {
            return runtime.name().into();
        }
        return format!("rable_resource_fn_{id}");
    }
    if let Flavor::CheckedScalar {
        wrapper_id,
        global_id,
        ..
    } = flavor
        && id == wrapper_id
    {
        return global_id.map_or_else(
            || "rable_entry_scalar".into(),
            |n| format!("rable_entry_scalar_{n}"),
        );
    }
    if let Flavor::LineReportMain { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if let Some((name, _)) = line_report_import(id) {
            return name.into();
        }
    }
    if let Flavor::LineExitMain { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if let Some((name, _)) = line_exit_import(id) {
            return name.into();
        }
    }
    if let Flavor::ByteStdioMain { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if let Some((name, _)) = byte_stdio_import(id) {
            return name.into();
        }
    }
    if let Flavor::RuntimeMain { entry_id } = flavor {
        if id == entry_id {
            return "rable_main".into();
        }
        if id == CHECKED_COMPANION_IMPORT {
            return "rable_entry_scalar".into();
        }
        if let Some(runtime) = RuntimeImport::from_id(id) {
            return runtime.name().into();
        }
    }
    if let Flavor::Closed { entry_id } = flavor
        && id == entry_id
    {
        "rable_entry".into()
    } else if global {
        format!("rable_o0_fn_{id}")
    } else {
        format!("rable_fn_{id}")
    }
}
fn align8(n: usize) -> Result<usize, String> {
    n.checked_add(7)
        .map(|v| v & !7)
        .ok_or_else(|| "O0 reloc object alignment overflow".into())
}
fn put(bytes: &mut [u8], at: usize, value: &[u8]) {
    bytes[at..at + value.len()].copy_from_slice(value);
}
fn get<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], String> {
    let end = at.checked_add(N).ok_or("O0 reloc object field overflow")?;
    bytes
        .get(at..end)
        .ok_or("O0 reloc object truncated field")?
        .try_into()
        .map_err(|_| "O0 reloc object field extent".into())
}
fn u16_at(b: &[u8], at: usize) -> Result<u16, String> {
    Ok(u16::from_le_bytes(get(b, at)?))
}
fn u32_at(b: &[u8], at: usize) -> Result<u32, String> {
    Ok(u32::from_le_bytes(get(b, at)?))
}
fn u64_at(b: &[u8], at: usize) -> Result<u64, String> {
    Ok(u64::from_le_bytes(get(b, at)?))
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Section {
    name: u32,
    kind: u32,
    flags: u64,
    address: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    stride: u64,
}
impl Section {
    fn write(self, out: &mut [u8]) {
        put(out, 0, &self.name.to_le_bytes());
        put(out, 4, &self.kind.to_le_bytes());
        put(out, 8, &self.flags.to_le_bytes());
        put(out, 16, &self.address.to_le_bytes());
        put(out, 24, &self.offset.to_le_bytes());
        put(out, 32, &self.size.to_le_bytes());
        put(out, 40, &self.link.to_le_bytes());
        put(out, 44, &self.info.to_le_bytes());
        put(out, 48, &self.align.to_le_bytes());
        put(out, 56, &self.stride.to_le_bytes());
    }
    fn read(b: &[u8]) -> Result<Self, String> {
        Ok(Self {
            name: u32_at(b, 0)?,
            kind: u32_at(b, 4)?,
            flags: u64_at(b, 8)?,
            address: u64_at(b, 16)?,
            offset: u64_at(b, 24)?,
            size: u64_at(b, 32)?,
            link: u32_at(b, 40)?,
            info: u32_at(b, 44)?,
            align: u64_at(b, 48)?,
            stride: u64_at(b, 56)?,
        })
    }
}

/// The object is only bytes plus explicitly unresolved typed companion
/// imports. No external linker or arbitrary symbol string is accepted.
pub(super) fn encode(input: RelocText<'_>) -> Result<Vec<u8>, String> {
    bounds(input)?;
    let mut entries: Vec<_> = input
        .definitions
        .iter()
        .map(|d| (d.id, d.export, Some((d.start, d.end))))
        .chain(input.imports.iter().map(|i| (i.id, true, None)))
        .collect();
    // ELF places locals first, then defined/undefined globals in canonical
    // source-ID order. The fixed entry (closed flavor) is the sole global.
    entries.sort_by_key(|&(id, global, _)| (global, id));
    let mut strings = vec![0];
    let mut symbols = vec![0; SYMBOL];
    let mut symbol_index = BTreeMap::new();
    for (i, (id, global, range)) in entries.iter().enumerate() {
        symbol_index.insert(*id, (i + 1) as u64);
        let offset = strings.len() as u32;
        strings.extend(name(*id, *global, input.flavor).as_bytes());
        strings.push(0);
        let mut sym = [0; SYMBOL];
        put(&mut sym, 0, &offset.to_le_bytes());
        sym[4] = if *global { 0x12 } else { 0x02 };
        if let Some((start, end)) = range {
            put(&mut sym, 6, &1u16.to_le_bytes());
            put(&mut sym, 8, &(*start as u64).to_le_bytes());
            put(&mut sym, 16, &((end - start) as u64).to_le_bytes());
        }
        symbols.extend_from_slice(&sym);
    }
    let mut calls: Vec<_> = input.calls.iter().collect();
    calls.sort_by_key(|c| c.opcode_offset);
    let mut relocations = Vec::new();
    for c in calls {
        let sym = *symbol_index
            .get(&c.callee)
            .ok_or("O0 reloc object missing serialized callee")?;
        relocations.extend_from_slice(&((c.opcode_offset + 1) as u64).to_le_bytes());
        relocations.extend_from_slice(&((sym << 32) | R_X86_64_PC32).to_le_bytes());
        relocations.extend_from_slice(&CALL_ADDEND.to_le_bytes());
    }
    let mut image = vec![0; HEADER];
    image.extend_from_slice(input.text);
    let rela_at = align8(image.len())?;
    image.resize(rela_at, 0);
    image.extend(&relocations);
    let sym_at = image.len();
    image.extend(&symbols);
    let str_at = image.len();
    image.extend(&strings);
    let shstr_at = image.len();
    image.extend(SH_NAMES);
    let note_at = image.len();
    let shoff = align8(note_at)?;
    let extent = shoff
        .checked_add(SHDR * SECTION_COUNT)
        .ok_or("O0 reloc object section extent")?;
    image.resize(extent, 0);
    put(&mut image, 0, &IDENT);
    put(&mut image, 16, &1u16.to_le_bytes());
    put(&mut image, 18, &62u16.to_le_bytes());
    put(&mut image, 20, &1u32.to_le_bytes());
    put(&mut image, 40, &(shoff as u64).to_le_bytes());
    put(&mut image, 52, &64u16.to_le_bytes());
    put(&mut image, 58, &64u16.to_le_bytes());
    put(&mut image, 60, &7u16.to_le_bytes());
    put(&mut image, 62, &5u16.to_le_bytes());
    let sections = [
        Section::default(),
        Section {
            name: 1,
            kind: 1,
            flags: 6,
            offset: 64,
            size: input.text.len() as u64,
            align: 16,
            ..Section::default()
        },
        Section {
            name: 7,
            kind: 4,
            flags: 0x40,
            offset: rela_at as u64,
            size: relocations.len() as u64,
            link: 3,
            info: 1,
            align: 8,
            stride: RELA as u64,
            ..Section::default()
        },
        Section {
            name: 18,
            kind: 2,
            offset: sym_at as u64,
            size: symbols.len() as u64,
            link: 4,
            info: (1 + input.definitions.iter().filter(|d| !d.export).count()) as u32,
            align: 8,
            stride: SYMBOL as u64,
            ..Section::default()
        },
        Section {
            name: 26,
            kind: 3,
            offset: str_at as u64,
            size: strings.len() as u64,
            align: 1,
            ..Section::default()
        },
        Section {
            name: 34,
            kind: 3,
            offset: shstr_at as u64,
            size: SH_NAMES.len() as u64,
            align: 1,
            ..Section::default()
        },
        Section {
            name: 44,
            kind: 1,
            offset: note_at as u64,
            align: 1,
            ..Section::default()
        },
    ];
    let (rows, tail) = image[shoff..].as_chunks_mut::<SHDR>();
    if !tail.is_empty() || rows.len() != SECTION_COUNT {
        return Err("O0 reloc object section table shape".into());
    }
    for (row, section) in rows.iter_mut().zip(sections) {
        section.write(row);
    }
    validate(&image, input)?;
    Ok(image)
}

/// Independent read-back of actual section metadata, symbol entries and
/// ordered relocation records. Fields are checked against the exact typed
/// catalog and original text, not an encode-equals-encode roundtrip.
pub(super) fn validate(image: &[u8], input: RelocText<'_>) -> Result<(), String> {
    bounds(input)?;
    if image.get(..16) != Some(IDENT.as_slice())
        || u16_at(image, 16)? != 1
        || u16_at(image, 18)? != 62
        || u32_at(image, 20)? != 1
        || u64_at(image, 24)? != 0
        || u64_at(image, 32)? != 0
        || u32_at(image, 48)? != 0
        || u16_at(image, 52)? != 64
        || u16_at(image, 54)? != 0
        || u16_at(image, 56)? != 0
        || u16_at(image, 58)? != 64
        || u16_at(image, 60)? != 7
        || u16_at(image, 62)? != 5
    {
        return Err("O0 reloc object exact ET_REL header differs".into());
    }
    let shoff =
        usize::try_from(u64_at(image, 40)?).map_err(|_| "O0 reloc section header offset")?;
    if !shoff.is_multiple_of(8) || shoff < 64 || shoff.checked_add(7 * 64) != Some(image.len()) {
        return Err("O0 reloc object section header extent".into());
    }
    let actual = image[shoff..]
        .as_chunks::<64>()
        .0
        .iter()
        .map(|b| Section::read(b))
        .collect::<Result<Vec<_>, _>>()?;
    let text_end = 64 + input.text.len();
    let rela_at = align8(text_end)?;
    let rela_size = 24 * input.calls.len();
    let sym_at = rela_at + rela_size;
    let sym_size = 24 * (1 + input.definitions.len() + input.imports.len());
    let str_at = sym_at + sym_size;
    let mut locals: Vec<_> = input.definitions.iter().filter(|d| !d.export).collect();
    locals.sort_by_key(|d| d.id);
    let local_count = 1 + locals.len();
    let mut globals = BTreeMap::new();
    for d in input.definitions.iter().filter(|d| d.export) {
        globals.insert(d.id, Some(d));
    }
    for i in input.imports {
        globals.insert(i.id, None);
    }
    let mut ordered: Vec<_> = locals.into_iter().map(|d| (d.id, false, Some(d))).collect();
    ordered.extend(globals.into_iter().map(|(id, d)| (id, true, d)));
    let mut strings = vec![0];
    let mut names = vec![];
    for (id, global, _) in &ordered {
        names.push(strings.len());
        strings.extend(name(*id, *global, input.flavor).as_bytes());
        strings.push(0);
    }
    let shstr_at = str_at + strings.len();
    let note_at = shstr_at + SH_NAMES.len();
    if align8(note_at)? != shoff {
        return Err("O0 reloc object canonical extent/order differs".into());
    }
    let expected = [
        Section::default(),
        Section {
            name: 1,
            kind: 1,
            flags: 6,
            offset: 64,
            size: input.text.len() as u64,
            align: 16,
            ..Section::default()
        },
        Section {
            name: 7,
            kind: 4,
            flags: 0x40,
            offset: rela_at as u64,
            size: rela_size as u64,
            link: 3,
            info: 1,
            align: 8,
            stride: 24,
            ..Section::default()
        },
        Section {
            name: 18,
            kind: 2,
            offset: sym_at as u64,
            size: sym_size as u64,
            link: 4,
            info: local_count as u32,
            align: 8,
            stride: 24,
            ..Section::default()
        },
        Section {
            name: 26,
            kind: 3,
            offset: str_at as u64,
            size: strings.len() as u64,
            align: 1,
            ..Section::default()
        },
        Section {
            name: 34,
            kind: 3,
            offset: shstr_at as u64,
            size: SH_NAMES.len() as u64,
            align: 1,
            ..Section::default()
        },
        Section {
            name: 44,
            kind: 1,
            offset: note_at as u64,
            align: 1,
            ..Section::default()
        },
    ];
    if actual != expected
        || image.get(64..text_end) != Some(input.text)
        || image.get(str_at..shstr_at) != Some(strings.as_slice())
        || image.get(shstr_at..note_at) != Some(SH_NAMES)
        || image
            .get(text_end..rela_at)
            .is_none_or(|b| b.iter().any(|&v| v != 0))
        || image
            .get(note_at..shoff)
            .is_none_or(|b| b.iter().any(|&v| v != 0))
    {
        return Err("O0 reloc object exact sections/strings/text/padding differ".into());
    }
    let syms = &image[sym_at..str_at];
    if syms[..24].iter().any(|&v| v != 0) {
        return Err("O0 reloc object null symbol differs".into());
    }
    let mut ids_by_index = vec![None];
    for (i, (id, global, d)) in ordered.into_iter().enumerate() {
        let sym = &syms[(i + 1) * 24..(i + 2) * 24];
        let (section, value, size) =
            d.map_or((0, 0, 0), |d| (1, d.start as u64, (d.end - d.start) as u64));
        if u32_at(sym, 0)? != names[i] as u32
            || sym[4] != if global { 0x12 } else { 2 }
            || sym[5] != 0
            || u16_at(sym, 6)? != section
            || u64_at(sym, 8)? != value
            || u64_at(sym, 16)? != size
        {
            return Err("O0 reloc object exact typed symbol metadata differs".into());
        }
        ids_by_index.push(Some(id));
    }
    let mut calls: BTreeMap<_, _> = input
        .calls
        .iter()
        .map(|c| (c.opcode_offset + 1, c))
        .collect();
    let mut prior = None;
    for r in image[rela_at..sym_at].as_chunks::<24>().0 {
        let at = usize::try_from(u64_at(r, 0)?).map_err(|_| "O0 reloc object offset bound")?;
        let info = u64_at(r, 8)?;
        let idx = usize::try_from(info >> 32).map_err(|_| "O0 reloc object symbol index bound")?;
        let c = calls
            .remove(&at)
            .ok_or("O0 reloc object unexpected or repeated relocation")?;
        if prior.is_some_and(|p| at <= p)
            || info & 0xffff_ffff != 2
            || u64_at(r, 16)? != (-4i64 as u64)
            || ids_by_index.get(idx).copied().flatten() != Some(c.callee)
        {
            return Err("O0 reloc object call target/type/addend/order differs".into());
        }
        prior = Some(at);
    }
    if !calls.is_empty() {
        return Err("O0 reloc object missing exact relocation".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn sig(params: &[Word], result: Word) -> Signature {
        Signature {
            params: params.to_vec(),
            result,
        }
    }
    fn fixture() -> (Vec<u8>, Vec<Definition>, Vec<Import>, Vec<CallSite>) {
        let text = vec![0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0xc3, 0xc3];
        let defs = vec![
            Definition {
                id: 4,
                start: 0,
                end: 11,
                signature: sig(&[], Word::U64),
                export: true,
            },
            Definition {
                id: 2,
                start: 11,
                end: 12,
                signature: sig(&[Word::Bool], Word::U64),
                export: false,
            },
        ];
        let imports = vec![Import {
            id: 1,
            signature: sig(&[Word::U64], Word::Bool),
        }];
        let calls = vec![
            CallSite {
                caller: 4,
                block: 0,
                statement: 0,
                callee: 2,
                opcode_offset: 0,
                next_offset: 5,
                signature: defs[1].signature.clone(),
            },
            CallSite {
                caller: 4,
                block: 0,
                statement: 1,
                callee: 1,
                opcode_offset: 5,
                next_offset: 10,
                signature: imports[0].signature.clone(),
            },
        ];
        (text, defs, imports, calls)
    }
    #[test]
    fn reloc_object_exact_local_and_typed_import_relocations_no_link() {
        let (text, defs, imports, calls) = fixture();
        let input = RelocText {
            text: &text,
            definitions: &defs,
            imports: &imports,
            calls: &calls,
            flavor: Flavor::Companion,
        };
        let bytes = encode(input).unwrap();
        assert_eq!(bytes, encode(input).unwrap());
        validate(&bytes, input).unwrap();
        let shoff = u64_at(&bytes, 40).unwrap() as usize;
        let rela = Section::read(&bytes[shoff + 2 * 64..shoff + 3 * 64]).unwrap();
        assert_eq!(rela.size, 48);
        let a = rela.offset as usize;
        assert_eq!(u64_at(&bytes, a).unwrap(), 1);
        assert_eq!(u64_at(&bytes, a + 8).unwrap(), (1 << 32) | 2);
        assert_eq!(u64_at(&bytes, a + 16).unwrap(), -4i64 as u64);
        assert_eq!(u64_at(&bytes, a + 24).unwrap(), 6);
        assert_eq!(u64_at(&bytes, a + 32).unwrap(), (2 << 32) | 2);
        let syms = Section::read(&bytes[shoff + 3 * 64..shoff + 4 * 64]).unwrap();
        assert_eq!(syms.info, 2);
        let import_symbol = syms.offset as usize + 2 * 24;
        assert_eq!(bytes[import_symbol + 4], 0x12);
        assert_eq!(u16_at(&bytes, import_symbol + 6).unwrap(), 0);
        assert_eq!(u64_at(&bytes, import_symbol + 8).unwrap(), 0);
        assert_eq!(u64_at(&bytes, import_symbol + 16).unwrap(), 0);
        let strings = Section::read(&bytes[shoff + 4 * 64..shoff + 5 * 64]).unwrap();
        assert_eq!(
            &bytes[strings.offset as usize..(strings.offset + strings.size) as usize],
            b"\0rable_fn_2\0rable_o0_fn_1\0rable_o0_fn_4\0"
        );
        let rev = vec![calls[1].clone(), calls[0].clone()];
        assert_eq!(
            bytes,
            encode(RelocText {
                calls: &rev,
                ..input
            })
            .unwrap()
        );
        assert!(
            encode(RelocText {
                flavor: Flavor::Closed { entry_id: 4 },
                ..input
            })
            .is_err()
        );
    }

    #[test]
    fn reloc_object_retains_original_types_even_when_elf_bytes_match() {
        let (text, defs, imports, calls) = fixture();
        let input = RelocText {
            text: &text,
            definitions: &defs,
            imports: &imports,
            calls: &calls,
            flavor: Flavor::Companion,
        };
        let candidate = RelocObject::new(input).unwrap();
        candidate.check_binding(input).unwrap();
        let mut substituted_imports = imports.clone();
        let mut substituted_calls = calls.clone();
        substituted_imports[0].signature.result = Word::U64;
        substituted_calls[1].signature.result = Word::U64;
        let substituted = RelocText {
            imports: &substituted_imports,
            calls: &substituted_calls,
            ..input
        };
        // ELF alone cannot express this source signature difference.
        assert_eq!(candidate.bytes(), encode(substituted).unwrap());
        assert!(candidate.check_binding(substituted).is_err());
    }
    #[test]
    fn reloc_object_rejects_all_single_byte_tamper_and_truncation() {
        let (text, defs, imports, calls) = fixture();
        let input = RelocText {
            text: &text,
            definitions: &defs,
            imports: &imports,
            calls: &calls,
            flavor: Flavor::Companion,
        };
        let good = encode(input).unwrap();
        for at in 0..good.len() {
            let mut bad = good.clone();
            bad[at] ^= 1;
            assert!(validate(&bad, input).is_err(), "byte {at}");
        }
        for len in 0..good.len() {
            assert!(validate(&good[..len], input).is_err());
        }
        let mut bad = good;
        bad.push(0);
        assert!(validate(&bad, input).is_err());
    }
    #[test]
    fn reloc_object_rejects_unknown_duplicate_untyped_or_malformed_call_sites() {
        let (text, defs, imports, calls) = fixture();
        let input = RelocText {
            text: &text,
            definitions: &defs,
            imports: &imports,
            calls: &calls,
            flavor: Flavor::Companion,
        };
        assert!(
            encode(RelocText {
                imports: &[],
                ..input
            })
            .is_err()
        );
        assert!(
            encode(RelocText {
                calls: &calls[..1],
                ..input
            })
            .is_err()
        );
        let duplicates = vec![imports[0].clone(), imports[0].clone()];
        assert!(
            encode(RelocText {
                imports: &duplicates,
                ..input
            })
            .is_err()
        );
        let collision = vec![Import {
            id: 2,
            signature: imports[0].signature.clone(),
        }];
        assert!(
            encode(RelocText {
                imports: &collision,
                ..input
            })
            .is_err()
        );
        for change in [
            CallSite {
                callee: 9,
                ..calls[0].clone()
            },
            CallSite {
                signature: sig(&[], Word::U64),
                ..calls[0].clone()
            },
            CallSite {
                next_offset: 4,
                ..calls[0].clone()
            },
            CallSite {
                opcode_offset: usize::MAX,
                ..calls[0].clone()
            },
            CallSite {
                caller: 2,
                ..calls[0].clone()
            },
            CallSite {
                statement: 1,
                ..calls[0].clone()
            },
        ] {
            let bad = vec![change, calls[1].clone()];
            assert!(
                encode(RelocText {
                    calls: &bad,
                    ..input
                })
                .is_err()
            );
        }
        let mut bad = text.clone();
        bad[1] = 1;
        assert!(
            encode(RelocText {
                text: &bad,
                ..input
            })
            .is_err()
        );
        bad[1] = 0;
        bad[0] = 0x90;
        assert!(
            encode(RelocText {
                text: &bad,
                ..input
            })
            .is_err()
        );
        let repeated = vec![
            calls[0].clone(),
            CallSite {
                statement: 2,
                ..calls[0].clone()
            },
            calls[1].clone(),
        ];
        assert!(
            encode(RelocText {
                calls: &repeated,
                ..input
            })
            .is_err()
        );
    }
    #[test]
    fn reloc_object_closed_local_only_zero_external_records() {
        let text = [0xe8, 0, 0, 0, 0, 0xc3, 0xc3];
        let s = sig(&[], Word::U64);
        let defs = [
            Definition {
                id: 2,
                start: 0,
                end: 6,
                signature: s.clone(),
                export: true,
            },
            Definition {
                id: 0,
                start: 6,
                end: 7,
                signature: s.clone(),
                export: false,
            },
        ];
        let calls = [CallSite {
            caller: 2,
            block: 0,
            statement: 0,
            callee: 0,
            opcode_offset: 0,
            next_offset: 5,
            signature: s,
        }];
        let i = RelocText {
            text: &text,
            definitions: &defs,
            imports: &[],
            calls: &calls,
            flavor: Flavor::Closed { entry_id: 2 },
        };
        let b = encode(i).unwrap();
        validate(&b, i).unwrap();
        assert!(
            encode(RelocText {
                flavor: Flavor::Closed { entry_id: 0 },
                ..i
            })
            .is_err()
        );
    }
}

#[cfg(test)]
mod retained_flavor_tests {
    use super::*;
    #[test]
    fn retained_scalar_and_resource_wire_flavors_are_not_reclassified_as_typed_vector() {
        let scalar = Signature {
            params: vec![
                Word::U8,
                Word::U16,
                Word::U32,
                Word::U64,
                Word::I8,
                Word::I16,
                Word::I32,
                Word::I64,
            ],
            result: Word::U64,
        };
        assert!(scalar.scalar());
        assert!(!scalar.legacy());
        let roles = Signature {
            params: vec![Word::TakeOwner, Word::SharedLoan, Word::ExclusiveLoan],
            result: Word::UnitResult,
        };
        assert!(!roles.scalar());
        assert!(!roles.legacy());
        let text = [0xe8, 0, 0, 0, 0, 0xc3, 0xc3];
        let definitions = [
            Definition {
                id: 63,
                start: 0,
                end: 6,
                signature: scalar.clone(),
                export: true,
            },
            Definition {
                id: 1,
                start: 6,
                end: 7,
                signature: scalar.clone(),
                export: false,
            },
        ];
        let calls = [CallSite {
            caller: 63,
            block: 0,
            statement: 0,
            callee: 1,
            opcode_offset: 0,
            next_offset: 5,
            signature: scalar,
        }];
        let closed = RelocText {
            text: &text,
            definitions: &definitions,
            imports: &[],
            calls: &calls,
            flavor: Flavor::CheckedScalar {
                wrapper_id: 63,
                source_id: 1,
                global_id: None,
            },
        };
        let object = RelocObject::new(closed).unwrap();
        assert!(object.check_binding(closed).is_ok());
        let closure = RelocText {
            flavor: Flavor::CheckedScalarClosure {
                wrapper_id: 63,
                source_id: 1,
            },
            ..closed
        };
        assert!(RelocObject::new(closure).is_ok());
        assert!(
            RelocObject::new(RelocText {
                flavor: Flavor::TypedVectorGraph { entry_id: 63 },
                ..closure
            })
            .is_err()
        );
        let runtime = RuntimeImport::New;
        let definitions = [Definition {
            id: 1,
            start: 0,
            end: 6,
            signature: Signature {
                params: vec![],
                result: Word::U64,
            },
            export: true,
        }];
        let imports = [Import {
            id: runtime.id(),
            signature: runtime.signature(),
        }];
        let calls = [CallSite {
            caller: 1,
            block: 0,
            statement: 0,
            callee: runtime.id(),
            opcode_offset: 0,
            next_offset: 5,
            signature: runtime.signature(),
        }];
        let old = RelocText {
            text: &text[..6],
            definitions: &definitions,
            imports: &imports,
            calls: &calls,
            flavor: Flavor::RuntimeMain { entry_id: 1 },
        };
        assert!(RelocObject::new(old).is_ok());
        assert!(
            RelocObject::new(RelocText {
                flavor: Flavor::TypedVectorGraph { entry_id: 1 },
                ..old
            })
            .is_err()
        );
    }

    #[test]
    fn original_resource_graph_still_has_its_own_export_and_import_namespace() {
        let runtime = RuntimeImport::New;
        let text = [0xe8, 0, 0, 0, 0, 0xc3];
        let definitions = [Definition {
            id: 0,
            start: 0,
            end: text.len(),
            signature: Signature {
                params: vec![],
                result: Word::U8,
            },
            export: true,
        }];
        let imports = [Import {
            id: runtime.graph_id(),
            signature: runtime.signature(),
        }];
        let calls = [CallSite {
            caller: 0,
            block: 0,
            statement: 0,
            callee: runtime.graph_id(),
            opcode_offset: 0,
            next_offset: 5,
            signature: runtime.signature(),
        }];
        let graph = RelocText {
            text: &text,
            definitions: &definitions,
            imports: &imports,
            calls: &calls,
            flavor: Flavor::ResourceGraph { entry_id: 0 },
        };
        assert!(RelocObject::new(graph).is_ok());
        assert!(
            RelocObject::new(RelocText {
                flavor: Flavor::HeapAssociative {
                    entry_id: 0,
                    set: false
                },
                ..graph
            })
            .is_err()
        );
    }
}
