//! Private shared initial descriptor fixture. No descriptor escapes the held model.
use crate::o0::experimental::OwnO0Error;
use std::{
    fs::{self, File, OpenOptions},
    io::{Seek, SeekFrom, Write},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt},
};
type R<T> = Result<T, OwnO0Error>;
const NAMES: [&str; 3] = ["stdin", "stdout", "stderr"];
fn reject(label: &str, why: impl std::fmt::Display) -> OwnO0Error {
    OwnO0Error::BindingRejected(format!("{label}: {why}"))
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Identity {
    dev: u64,
    ino: u64,
    uid: u32,
}
impl Identity {
    fn of(meta: &fs::Metadata) -> Self {
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            uid: meta.uid(),
        }
    }
}

// Initial descriptor fixture only. Retain the real directory and three real
// descriptors. No descriptor or path can escape through the public callback.
pub(super) struct Descriptors {
    input: &'static [u8],
    label: &'static str,
    pub(super) directory: tempfile::TempDir,
    dir: File,
    dir_identity: Identity,
    pub(super) files: [File; 3],
    identities: [Identity; 3],
}
impl Descriptors {
    pub(super) fn new(
        directory: tempfile::TempDir,
        input: &'static [u8],
        label: &'static str,
    ) -> R<Self> {
        let rejected = |why: std::io::Error| reject(label, why);
        let dir = File::open(directory.path()).map_err(rejected)?;
        let dir_identity = Identity::of(&dir.metadata().map_err(rejected)?);
        let mut files = Vec::new();
        let mut identities = Vec::new();
        for (i, name) in NAMES.iter().enumerate() {
            let mut file = OpenOptions::new()
                .create_new(true)
                .read(true)
                .write(true)
                .mode(0o600)
                .open(directory.path().join(name))
                .map_err(rejected)?;
            if i == 0 {
                file.write_all(input).map_err(rejected)?;
            }
            file.seek(SeekFrom::Start(0)).map_err(rejected)?;
            identities.push(Identity::of(&file.metadata().map_err(rejected)?));
            files.push(file);
        }
        let this = Self {
            input,
            label,
            directory,
            dir,
            dir_identity,
            files: files
                .try_into()
                .map_err(|_| reject(label, "descriptor count differs"))?,
            identities: identities
                .try_into()
                .map_err(|_| reject(label, "descriptor identity count differs"))?,
        };
        this.check()?;
        Ok(this)
    }
    pub(super) fn check(&self) -> R<()> {
        let rejected = |why: std::io::Error| reject(self.label, why);
        let held = self.dir.metadata().map_err(rejected)?;
        let named = fs::symlink_metadata(self.directory.path()).map_err(rejected)?;
        if !held.is_dir()
            || !named.is_dir()
            || Identity::of(&held) != self.dir_identity
            || Identity::of(&named) != self.dir_identity
            || held.mode() & 0o7777 != 0o700
            || named.mode() & 0o7777 != 0o700
        {
            return Err(reject(
                self.label,
                "descriptor private directory identity or mode differs",
            ));
        }
        let names = fs::read_dir(self.directory.path())
            .map_err(rejected)?
            .map(|r| r.map(|e| e.file_name()))
            .collect::<Result<std::collections::BTreeSet<_>, _>>()
            .map_err(rejected)?;
        if names
            != NAMES
                .iter()
                .copied()
                .map(std::ffi::OsString::from)
                .collect()
            || self.identities.iter().enumerate().any(|(i, id)| {
                id.dev != self.dir_identity.dev
                    || id.uid != self.dir_identity.uid
                    || self.identities[..i].contains(id)
            })
        {
            return Err(reject(
                self.label,
                "descriptor inventory or distinct owner/inode differs",
            ));
        }
        for (i, name) in NAMES.iter().enumerate() {
            let file = &self.files[i];
            let held = file.metadata().map_err(rejected)?;
            let named = fs::symlink_metadata(self.directory.path().join(name)).map_err(rejected)?;
            let expected = if i == 0 { self.input } else { &[] };
            for meta in [&held, &named] {
                if !meta.is_file()
                    || Identity::of(meta) != self.identities[i]
                    || meta.nlink() != 1
                    || meta.mode() & 0o7777 != 0o600
                    || meta.len() != expected.len() as u64
                {
                    return Err(reject(
                        self.label,
                        "descriptor file identity, mode, link or length differs",
                    ));
                }
            }
            let mut data = vec![0; expected.len()];
            file.read_exact_at(&mut data, 0).map_err(rejected)?;
            let mut handle = file;
            if data != expected || handle.stream_position().map_err(rejected)? != 0 {
                return Err(reject(
                    self.label,
                    "descriptor contents or initial offset differs",
                ));
            }
        }
        Ok(())
    }
    pub(super) fn finish(self) -> R<()> {
        let label = self.label;
        self.check()?;
        let Self {
            directory,
            dir,
            files,
            ..
        } = self;
        drop(files);
        drop(dir);
        directory.close().map_err(|why| reject(label, why))
    }
}
