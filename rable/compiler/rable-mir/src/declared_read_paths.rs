//! Finite modeled declaration of caller-selected read paths.
//! This is lexical exact-name binding, not OS authorization or path
//! containment. No host files, descriptors, operations or executable ABI.
use crate::file_validator::{MAX_PATH_BYTES, MAX_VALIDATOR_BYTES};

pub const MAX_DECLARED_PATHS: usize = 4;
pub const INVALID_PATH: u8 = 134;
pub const UNDECLARED_PATH: u8 = 131;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PathInput {
    pub bytes: [u8; MAX_PATH_BYTES],
    pub used: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclarationError {
    Count,
    InvalidName,
    DuplicateName,
    FileBound,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathError {
    Invalid,
    Undeclared,
}
impl PathError {
    pub fn transport_code(self) -> u8 {
        match self {
            Self::Invalid => INVALID_PATH,
            Self::Undeclared => UNDECLARED_PATH,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredReadPaths {
    paths: Vec<Vec<u8>>,
    file_limit: u64,
}

// Borrow binds the selected logical identity to the exact declaration,
// not merely to an index/name that can be transplanted into another one.
#[derive(Clone, Copy, Debug)]
pub struct ReadPathId<'a> {
    declaration: &'a DeclaredReadPaths,
    index: usize,
}

fn valid_name(bytes: &[u8]) -> bool {
    !bytes.is_empty()
        && bytes.len() <= MAX_PATH_BYTES
        && bytes != b"."
        && bytes != b".."
        && bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || matches!(*b, b'.' | b'-' | b'_'))
}

impl DeclaredReadPaths {
    /// This deliberately small first profile has a single file-size bound
    /// and exact, single-component ASCII names. It does not normalize or
    /// case-fold, and provides no claim about the target filesystem.
    pub fn new(names: &[&[u8]], file_limit: u64) -> Result<Self, DeclarationError> {
        if !(1..=MAX_DECLARED_PATHS).contains(&names.len()) {
            return Err(DeclarationError::Count);
        }
        if file_limit > MAX_VALIDATOR_BYTES {
            return Err(DeclarationError::FileBound);
        }
        for (i, &name) in names.iter().enumerate() {
            if !valid_name(name) {
                return Err(DeclarationError::InvalidName);
            }
            if names[..i].contains(&name) {
                return Err(DeclarationError::DuplicateName);
            }
        }
        Ok(Self {
            paths: names.iter().map(|n| n.to_vec()).collect(),
            file_limit,
        })
    }
    pub fn names(&self) -> &[Vec<u8>] {
        &self.paths
    }
    pub fn file_limit(&self) -> u64 {
        self.file_limit
    }
    /// Pure preflight before any modeled allocation or IO.
    pub fn select(&self, input: &PathInput) -> Result<ReadPathId<'_>, PathError> {
        let used = usize::try_from(input.used).map_err(|_| PathError::Invalid)?;
        let name = input.bytes.get(..used).ok_or(PathError::Invalid)?;
        if !valid_name(name) {
            return Err(PathError::Invalid);
        }
        let index = self
            .paths
            .iter()
            .position(|p| p.as_slice() == name)
            .ok_or(PathError::Undeclared)?;
        Ok(ReadPathId {
            declaration: self,
            index,
        })
    }
    pub fn resolve(&self, id: ReadPathId<'_>) -> Option<&[u8]> {
        let index = self.index(id)?;
        self.paths.get(index).map(Vec::as_slice)
    }
    pub fn index(&self, id: ReadPathId<'_>) -> Option<usize> {
        if !std::ptr::eq(self, id.declaration) {
            return None;
        }
        (id.index < self.paths.len()).then_some(id.index)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn input(bytes: &[u8], used: u64) -> PathInput {
        let mut data = [255; MAX_PATH_BYTES];
        data[..bytes.len()].copy_from_slice(bytes);
        PathInput { bytes: data, used }
    }
    #[test]
    fn exact_active_bytes_and_origin_of_modeled_identifier() {
        let d = DeclaredReadPaths::new(&[b"sample-a", b"sample-ab"], 17).unwrap();
        let other = d.clone();
        let a = d.select(&input(b"sample-ab", 8)).unwrap();
        let b = d.select(&input(b"sample-ab", 9)).unwrap();
        assert_eq!(d.resolve(a), Some(&b"sample-a"[..]));
        assert_eq!(d.resolve(b), Some(&b"sample-ab"[..]));
        assert_eq!(other.resolve(a), None);
        assert!(matches!(
            d.select(&input(b"sample-A", 8)),
            Err(PathError::Undeclared)
        ));
        assert!(matches!(
            d.select(&input(b"sample-a!", 9)),
            Err(PathError::Invalid)
        ));
    }
    #[test]
    fn bounds_and_shape_are_closed() {
        for n in [
            b"".as_slice(),
            b".",
            b"..",
            b"x/y",
            b"x\\y",
            b"x:y",
            b"x\0y",
            b"\x80",
        ] {
            assert_eq!(
                DeclaredReadPaths::new(&[n], 17),
                Err(DeclarationError::InvalidName)
            );
        }
        let max = [b'a'; 32];
        assert!(DeclaredReadPaths::new(&[&max], 4096).is_ok());
        let d = DeclaredReadPaths::new(&[b"a"], 0).unwrap();
        for used in [0, 33, u64::MAX] {
            assert!(matches!(
                d.select(&input(b"a", used)),
                Err(PathError::Invalid)
            ));
        }
        assert_eq!(DeclaredReadPaths::new(&[], 0), Err(DeclarationError::Count));
        assert_eq!(
            DeclaredReadPaths::new(&[b"a", b"a"], 0),
            Err(DeclarationError::DuplicateName)
        );
        assert_eq!(
            DeclaredReadPaths::new(&[b"a"], 4097),
            Err(DeclarationError::FileBound)
        );
    }
}
