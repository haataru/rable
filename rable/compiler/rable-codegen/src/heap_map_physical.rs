//! One explicit Linux acceptance run per fixed benign heap-map source.
//! No public route, user source, user path, general heap certification or
//! modeled OOM host test. The complete independent gate verifies one retained
//! 0400 image first; only that exact file receives executable mode.
use super::*;
use crate::heap_map_gate::{FixedMapNativeKind as Kind, FixedMapPreflight, prepare_fixed_physical};
use std::{
    io::{Seek, Write},
    process::Command,
    time::{Duration, Instant},
};
type Result<T> = std::result::Result<T, String>;
const INPUT: &[u8] = b"unused private heap map input";
const LIMIT: Duration = Duration::from_secs(5);

struct Ready {
    preflight: FixedMapPreflight,
}
impl Ready {
    fn new(kind: Kind) -> Result<Self> {
        let preflight = prepare_fixed_physical(kind)?;
        if preflight.kind() != kind {
            return Err("map fixed preflight kind differs".into());
        }
        preflight.artifact().check()?;
        Ok(Self { preflight })
    }
    fn check(&self) -> Result<()> {
        self.preflight.artifact().check()
    }
    fn run(self) -> Result<u8> {
        self.check()?;
        let f = self.preflight.artifact();
        // Mode changes only on the already-held, completely verified
        // original inode, never a caller-provided path or substitute image.
        f.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        f.check_mode(0o500)?;
        let result = run_original(ExactPhysical::Narrow(&self));
        f.check_mode(0o500)?;
        // Return to non-executable mode when finished, even on a child
        // status failure. The enclosing TempDir then removes this fixture.
        f.original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        self.check()?;
        let actual = result?;
        if actual != self.preflight.kind().normal() {
            return Err(format!("map native ordinary exit differs: {actual}"));
        }
        Ok(actual)
    }
}
fn file_length(path: &Path) -> Option<u64> {
    let meta = fs::symlink_metadata(path).ok()?;
    meta.is_file().then_some(meta.len())
}
fn make_new(path: &Path) -> Result<fs::File> {
    fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| e.to_string())
}
// Sole process path, reachable only by the explicit ignored exact tests
// through Ready. Normal host exit and descriptors are evidence, not physical
// map membership/allocator chronology, which remain independently modeled.
enum ExactPhysical<'a> {
    Narrow(&'a Ready),
    Wide(&'a WideReady),
    Slots256(&'a Slots256Ready),
    Slots4096(&'a Slots4096Ready),
    Set(&'a SetReady),
    Typed(&'a TypedReady),
    Iterator(&'a super::iterator::IteratorReady),
}
impl ExactPhysical<'_> {
    fn map_original(&self) -> Option<&LinkedHeapMap> {
        Some(match self {
            Self::Narrow(g) => g.preflight.artifact(),
            Self::Wide(g) => g.preflight.artifact(),
            Self::Slots256(g) => g.preflight.artifact(),
            Self::Slots4096(g) => g.preflight.artifact(),
            Self::Set(g) => &g.preflight.artifact().inner,
            // Typed wrapper accessed only through the sealed fixed-source preflight.
            Self::Typed(g) => &g.preflight.artifact().inner,
            Self::Iterator(_) => return None,
        })
    }
    fn paths(&self) -> Result<(&Path, &Path)> {
        match self {
            Self::Iterator(g) => Ok(g.paths()),
            _ => {
                let f = self.map_original().ok_or("fixed map original absent")?;
                Ok((f.directory.path(), &f.path))
            }
        }
    }
    fn check_executable(&self) -> Result<()> {
        match self {
            Self::Iterator(g) => g.check_executable(),
            _ => self
                .map_original()
                .ok_or("fixed map original absent")?
                .check_mode(0o500),
        }
    }
}
pub(super) fn run_iterator_original(ready: &super::iterator::IteratorReady) -> Result<u8> {
    run_original(ExactPhysical::Iterator(ready))
}
fn run_original(gate: ExactPhysical<'_>) -> Result<u8> {
    let (directory, path) = gate.paths()?;
    let dir = tempfile::tempdir_in(directory).map_err(|e| e.to_string())?;
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let stdin = dir.path().join("stdin");
    let stdout = dir.path().join("stdout");
    let stderr = dir.path().join("stderr");
    make_new(&stdin)?
        .write_all(INPUT)
        .map_err(|e| e.to_string())?;
    let output = make_new(&stdout)?;
    let err = make_new(&stderr)?;
    let mut input = fs::File::open(&stdin).map_err(|e| e.to_string())?;
    let deadline = Instant::now() + LIMIT;
    let mut command = Command::new("/usr/bin/prlimit");
    command
        .args(["--core=0:0", "--fsize=4096:4096", "--"])
        .arg(path)
        .env_clear()
        .env("PATH", "")
        .current_dir(dir.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(output)
        .stderr(err);
    gate.check_executable()?;
    let mut child = command.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let intact = file_length(&stdin) == Some(INPUT.len() as u64)
            && file_length(&stdout) == Some(0)
            && file_length(&stderr) == Some(0);
        match child.try_wait() {
            Ok(Some(s)) if intact && Instant::now() < deadline => break s,
            Ok(None) if intact && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("map physical child failed or exceeded time/stdio bounds".into());
            }
        }
    };
    if file_length(&stdin) != Some(INPUT.len() as u64)
        || file_length(&stdout) != Some(0)
        || file_length(&stderr) != Some(0)
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || fs::read(&stdin).map_err(|e| e.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err("map physical stdio/deadline differs".into());
    }
    status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .ok_or_else(|| format!("map physical abnormal exit: {status:?}"))
}

#[test]
fn private_heap_map_physical_all_three_preflight_without_launch() {
    for kind in [Kind::CollisionRehash, Kind::PeerMove, Kind::ZeroAndNoop] {
        let ready = Ready::new(kind).unwrap();
        ready.check().unwrap();
        assert_eq!(
            fs::metadata(&ready.preflight.artifact().path)
                .unwrap()
                .permissions()
                .mode()
                & 0o7777,
            0o400
        );
    }
}
#[test]
fn private_heap_map_physical_rejects_replaced_changed_wrong_mode_without_launch() {
    let ready = Ready::new(Kind::CollisionRehash).unwrap();
    let f = ready.preflight.artifact();
    let old = f.directory.path().join("retained-original");
    fs::rename(&f.path, &old).unwrap();
    fs::copy(&old, &f.path).unwrap();
    assert_eq!(fs::read(&f.path).unwrap(), f.bytes);
    assert!(ready.check().is_err());

    let ready = Ready::new(Kind::PeerMove).unwrap();
    let f = ready.preflight.artifact();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&f.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(ready.check().is_err());

    let ready = Ready::new(Kind::ZeroAndNoop).unwrap();
    fs::set_permissions(
        &ready.preflight.artifact().path,
        fs::Permissions::from_mode(0o600),
    )
    .unwrap();
    assert!(ready.check().is_err());
}
#[test]
#[ignore = "explicit controlled Linux heap-map collision/replacement/growth fixture; no default launch"]
fn private_heap_map_collision_rehash_native_after_exact_gate() {
    assert_eq!(
        Ready::new(Kind::CollisionRehash).unwrap().run().unwrap(),
        93
    );
}
#[test]
#[ignore = "explicit controlled Linux heap-map peer/move fixture; no default launch"]
fn private_heap_map_peer_move_native_after_exact_gate() {
    assert_eq!(Ready::new(Kind::PeerMove).unwrap().run().unwrap(), 41);
}
#[test]
#[ignore = "explicit controlled Linux heap-map zero/no-op fixture; no default launch"]
fn private_heap_map_zero_and_noop_native_after_exact_gate() {
    assert_eq!(Ready::new(Kind::ZeroAndNoop).unwrap().run().unwrap(), 0);
}

// Separate wide fixed-source preflight. There is intentionally no way to
// turn an ordinary or caller-created wide decoded artifact executable here.
use crate::heap_map_gate::{
    FixedWideMapNativeKind as WideKind, FixedWideMapPreflight, prepare_fixed_wide_physical,
};
struct WideReady {
    preflight: FixedWideMapPreflight,
}
impl WideReady {
    fn new(kind: WideKind) -> Result<Self> {
        let preflight = prepare_fixed_wide_physical(kind)?;
        if preflight.kind() != kind {
            return Err("wide map fixed kind differs".into());
        }
        let result = Self { preflight };
        result.check()?;
        Ok(result)
    }
    fn check(&self) -> Result<()> {
        let f = self.preflight.artifact();
        if f.tier() != self.preflight.kind().tier() {
            return Err("wide map exact retained tier differs".into());
        }
        f.check()
    }
    fn run(self) -> Result<u8> {
        self.check()?;
        let f = self.preflight.artifact();
        // Only the held file already matched against every full/short wide
        // source/reference/decoded history receives executable permission.
        f.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        if let Err(e) = f.check_mode(0o500) {
            let _ = f
                .original
                .set_permissions(fs::Permissions::from_mode(0o400));
            return Err(e);
        }
        let actual = run_original(ExactPhysical::Wide(&self));
        let unchanged = f.check_mode(0o500);
        // Return the same original inode to non-executable mode even if the
        // controlled child had an abnormal outcome.
        f.original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        unchanged?;
        self.check()?;
        let status = actual?;
        if status != self.preflight.kind().normal() {
            return Err(format!("wide map normal child exit differs: {status}"));
        }
        Ok(status)
    }
}
#[test]
fn private_wide_heap_map_physical_all_three_preflight_without_launch() {
    for kind in [WideKind::Collision16, WideKind::Grow64, WideKind::Peer64] {
        let ready = WideReady::new(kind).unwrap();
        ready.check().unwrap();
        let f = ready.preflight.artifact();
        assert_eq!(f.tier(), kind.tier());
        assert_eq!(
            fs::metadata(&f.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
    }
}
#[test]
fn private_wide_heap_map_physical_rejects_replaced_changed_wrong_mode_without_launch() {
    let ready = WideReady::new(WideKind::Collision16).unwrap();
    let f = ready.preflight.artifact();
    let old = f.directory.path().join("retained-original");
    fs::rename(&f.path, &old).unwrap();
    fs::copy(&old, &f.path).unwrap();
    assert_eq!(fs::read(&f.path).unwrap(), f.bytes);
    assert!(ready.check().is_err());

    let ready = WideReady::new(WideKind::Grow64).unwrap();
    let f = ready.preflight.artifact();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&f.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(ready.check().is_err());

    let ready = WideReady::new(WideKind::Peer64).unwrap();
    fs::set_permissions(
        &ready.preflight.artifact().path,
        fs::Permissions::from_mode(0o600),
    )
    .unwrap();
    assert!(ready.check().is_err());
}
#[test]
#[ignore = "explicit controlled Linux wide HashMap collision16 fixture; no default launch"]
fn private_wide_heap_map_collision16_native_after_exact_gate() {
    assert_eq!(
        WideReady::new(WideKind::Collision16)
            .unwrap()
            .run()
            .unwrap(),
        116
    );
}
#[test]
#[ignore = "explicit controlled Linux wide HashMap grow64 fixture; no default launch"]
fn private_wide_heap_map_grow64_native_after_exact_gate() {
    assert_eq!(
        WideReady::new(WideKind::Grow64).unwrap().run().unwrap(),
        211
    );
}
#[test]
#[ignore = "explicit controlled Linux wide HashMap peer64 fixture; no default launch"]
fn private_wide_heap_map_peer64_native_after_exact_gate() {
    assert_eq!(WideReady::new(WideKind::Peer64).unwrap().run().unwrap(), 77);
}

// Only the two sparse 256 fixtures have a physical constructor. The dense
// boundary fixture remains solely in the independent model test corpus.
use crate::heap_map_gate::{
    FixedSlots256MapNativeKind as Slots256Kind, FixedSlots256MapPreflight,
    prepare_fixed_slots256_physical,
};
struct Slots256Ready {
    preflight: FixedSlots256MapPreflight,
}
impl Slots256Ready {
    fn new(kind: Slots256Kind) -> Result<Self> {
        let preflight = prepare_fixed_slots256_physical(kind)?;
        if preflight.kind() != kind {
            return Err("sparse 256 map fixed kind differs".into());
        }
        let ready = Self { preflight };
        ready.check()?;
        Ok(ready)
    }
    fn check(&self) -> Result<()> {
        let f = self.preflight.artifact();
        if f.tier() != rable_mir::heap_map_graph::HeapMapTier::Slots256 || f.is_public_candidate() {
            return Err("sparse 256 map exact private tier differs".into());
        }
        f.check()
    }
    fn run(self) -> Result<u8> {
        self.check()?;
        let f = self.preflight.artifact();
        // All 15 exact full/short histories for this retained original have
        // been matched. Only now change this held file's mode by descriptor.
        f.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        if let Err(e) = f.check_mode(0o500) {
            let _ = f
                .original
                .set_permissions(fs::Permissions::from_mode(0o400));
            return Err(e);
        }
        let actual = run_original(ExactPhysical::Slots256(&self));
        let unchanged = f.check_mode(0o500);
        f.original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        unchanged?;
        self.check()?;
        let status = actual?;
        if status != self.preflight.kind().normal() {
            return Err(format!(
                "sparse 256 map normal child exit differs: {status}"
            ));
        }
        Ok(status)
    }
}

#[test]
fn private_slots256_heap_map_physical_both_preflight_without_launch() {
    for kind in [Slots256Kind::Collision256, Slots256Kind::Peer256] {
        let ready = Slots256Ready::new(kind).unwrap();
        ready.check().unwrap();
        let f = ready.preflight.artifact();
        assert_eq!(
            f.original.metadata().unwrap().permissions().mode() & 0o7777,
            0o400
        );
        assert_eq!(
            fs::metadata(&f.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
    }
}

#[test]
fn private_slots256_heap_map_physical_rejects_replaced_changed_wrong_mode_or_link_without_launch() {
    let ready = Slots256Ready::new(Slots256Kind::Collision256).unwrap();
    let f = ready.preflight.artifact();
    let sibling = f.directory.path().join("retained-link");
    fs::hard_link(&f.path, &sibling).unwrap();
    assert!(ready.check().is_err());
    fs::remove_file(&sibling).unwrap();
    ready.check().unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(ready.check().is_err());
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    ready.check().unwrap();
    let old = f.directory.path().join("retained-original");
    fs::rename(&f.path, &old).unwrap();
    fs::copy(&old, &f.path).unwrap();
    assert_eq!(fs::read(&f.path).unwrap(), f.bytes);
    assert!(ready.check().is_err());

    let ready = Slots256Ready::new(Slots256Kind::Peer256).unwrap();
    let f = ready.preflight.artifact();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&f.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(ready.check().is_err());
}

#[test]
#[ignore = "explicit controlled Linux sparse 256-slot HashMap collision fixture; no default launch"]
fn private_slots256_heap_map_collision256_native_after_exact_gate() {
    assert_eq!(
        Slots256Ready::new(Slots256Kind::Collision256)
            .unwrap()
            .run()
            .unwrap(),
        105
    );
}

#[test]
#[ignore = "explicit controlled Linux sparse 256-slot HashMap peer fixture; no default launch"]
fn private_slots256_heap_map_peer256_native_after_exact_gate() {
    assert_eq!(
        Slots256Ready::new(Slots256Kind::Peer256)
            .unwrap()
            .run()
            .unwrap(),
        77
    );
}

use crate::typed_heap_map_gate::{
    FixedTypedMapNativeKind as TypedKind, FixedTypedMapPreflight, prepare_fixed_typed_physical,
};
struct TypedReady {
    preflight: FixedTypedMapPreflight,
}
impl TypedReady {
    fn new(kind: TypedKind) -> Result<Self> {
        let preflight = prepare_fixed_typed_physical(kind)?;
        if preflight.kind() != kind {
            return Err("fixed typed map kind differs".into());
        }
        let ready = Self { preflight };
        ready.check()?;
        Ok(ready)
    }
    fn check(&self) -> Result<()> {
        let artifact = self.preflight.artifact();
        if artifact.inner.is_public_candidate()
            || artifact.inner.tier() != rable_mir::heap_map_graph::HeapMapTier::Slots8
        {
            return Err("fixed typed map private profile differs".into());
        }
        artifact.check()
    }
    fn run(self) -> Result<u8> {
        self.check()?;
        let f = &self.preflight.artifact().inner;
        // Only this held original, after all 15 typed proof/reference/byte/
        // decoded histories and exact normal exit, receives executable mode.
        f.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        if let Err(e) = f.check_mode(0o500) {
            let _ = f
                .original
                .set_permissions(fs::Permissions::from_mode(0o400));
            return Err(e);
        }
        let actual = run_original(ExactPhysical::Typed(&self));
        let unchanged = f.check_mode(0o500);
        f.original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        unchanged?;
        self.check()?;
        let status = actual?;
        if status != self.preflight.kind().normal() {
            return Err(format!(
                "fixed typed map normal child exit differs: {status}"
            ));
        }
        Ok(status)
    }
}

#[test]
fn private_typed_heap_map_physical_both_preflight_without_launch() {
    for kind in [TypedKind::Status, TypedKind::Payload] {
        let ready = TypedReady::new(kind).unwrap();
        ready.check().unwrap();
        let f = &ready.preflight.artifact().inner;
        assert_eq!(
            f.original.metadata().unwrap().permissions().mode() & 0o7777,
            0o400
        );
        assert_eq!(
            fs::metadata(&f.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
    }
}

#[test]
fn private_typed_heap_map_physical_rejects_replaced_changed_wrong_mode_or_link_without_launch() {
    let ready = TypedReady::new(TypedKind::Status).unwrap();
    let f = &ready.preflight.artifact().inner;
    let sibling = f.directory.path().join("retained-link");
    fs::hard_link(&f.path, &sibling).unwrap();
    assert!(ready.check().is_err());
    fs::remove_file(&sibling).unwrap();
    ready.check().unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(ready.check().is_err());
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    ready.check().unwrap();
    let old = f.directory.path().join("retained-original");
    fs::rename(&f.path, &old).unwrap();
    fs::copy(&old, &f.path).unwrap();
    assert_eq!(fs::read(&f.path).unwrap(), f.bytes);
    assert!(ready.check().is_err());

    let ready = TypedReady::new(TypedKind::Payload).unwrap();
    let f = &ready.preflight.artifact().inner;
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&f.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(ready.check().is_err());
}

#[test]
#[ignore = "explicit controlled Linux typed HashMap i16/bool status fixture; no default launch"]
fn private_typed_heap_map_i16_bool_status_native_after_exact_gate() {
    assert_eq!(
        TypedReady::new(TypedKind::Status).unwrap().run().unwrap(),
        1
    );
}

#[test]
#[ignore = "explicit controlled Linux typed HashMap u8/i16 payload fixture; no default launch"]
fn private_typed_heap_map_u8_i16_payload_native_after_exact_gate() {
    assert_eq!(
        TypedReady::new(TypedKind::Payload).unwrap().run().unwrap(),
        73
    );
}

use crate::heap_map_gate::{
    FixedSlots4096MapNativeKind as Slots4096Kind, FixedSlots4096MapPreflight,
    prepare_fixed_slots4096_physical,
};
struct Slots4096Ready {
    preflight: FixedSlots4096MapPreflight,
}
impl Slots4096Ready {
    fn new(kind: Slots4096Kind) -> Result<Self> {
        let preflight = prepare_fixed_slots4096_physical(kind)?;
        if preflight.kind() != kind {
            return Err("sparse 4096 map fixed kind differs".into());
        }
        let ready = Self { preflight };
        ready.check()?;
        Ok(ready)
    }
    fn check(&self) -> Result<()> {
        let f = self.preflight.artifact();
        if f.tier() != rable_mir::heap_map_graph::HeapMapTier::Slots4096 || f.is_public_candidate()
        {
            return Err("sparse 4096 map exact private tier differs".into());
        }
        f.check()
    }
    fn run(self) -> Result<u8> {
        self.check()?;
        let f = self.preflight.artifact();
        // All seven exact full/short histories for this retained original
        // have been matched; only this inode receives executable permission.
        f.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        if let Err(e) = f.check_mode(0o500) {
            let _ = f
                .original
                .set_permissions(fs::Permissions::from_mode(0o400));
            return Err(e);
        }
        let actual = run_original(ExactPhysical::Slots4096(&self));
        let unchanged = f.check_mode(0o500);
        f.original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        unchanged?;
        self.check()?;
        let status = actual?;
        if status != self.preflight.kind().normal() {
            return Err(format!(
                "sparse 4096 map normal child exit differs: {status}"
            ));
        }
        Ok(status)
    }
}

#[test]
fn private_slots4096_heap_map_physical_both_preflight_without_launch() {
    for kind in [Slots4096Kind::Rehash4096, Slots4096Kind::Peer4096] {
        let ready = Slots4096Ready::new(kind).unwrap();
        ready.check().unwrap();
        let f = ready.preflight.artifact();
        assert_eq!(
            f.original.metadata().unwrap().permissions().mode() & 0o7777,
            0o400
        );
        assert_eq!(
            fs::metadata(&f.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
    }
}

#[test]
fn private_slots4096_heap_map_physical_rejects_replaced_changed_wrong_mode_or_link_without_launch()
{
    let ready = Slots4096Ready::new(Slots4096Kind::Rehash4096).unwrap();
    let f = ready.preflight.artifact();
    let sibling = f.directory.path().join("retained-link");
    fs::hard_link(&f.path, &sibling).unwrap();
    assert!(ready.check().is_err());
    fs::remove_file(&sibling).unwrap();
    ready.check().unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(ready.check().is_err());
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    ready.check().unwrap();
    let old = f.directory.path().join("retained-original");
    fs::rename(&f.path, &old).unwrap();
    fs::copy(&old, &f.path).unwrap();
    assert_eq!(fs::read(&f.path).unwrap(), f.bytes);
    assert!(ready.check().is_err());

    let ready = Slots4096Ready::new(Slots4096Kind::Peer4096).unwrap();
    let f = ready.preflight.artifact();
    let last = f.bytes.len() - 1;
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut write = fs::OpenOptions::new().write(true).open(&f.path).unwrap();
    write.seek(std::io::SeekFrom::Start(last as u64)).unwrap();
    write.write_all(&[f.bytes[last] ^ 1]).unwrap();
    drop(write);
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert_eq!(fs::metadata(&f.path).unwrap().len(), f.bytes.len() as u64);
    assert!(ready.check().is_err());
}

#[test]
#[ignore = "explicit controlled Linux sparse 4096-slot HashMap rehash fixture; no default launch"]
fn private_slots4096_heap_map_rehash4096_native_after_exact_gate() {
    assert_eq!(
        Slots4096Ready::new(Slots4096Kind::Rehash4096)
            .unwrap()
            .run()
            .unwrap(),
        1
    );
}

#[test]
#[ignore = "explicit controlled Linux sparse 4096-slot HashMap peer fixture; no default launch"]
fn private_slots4096_heap_map_peer4096_native_after_exact_gate() {
    assert_eq!(
        Slots4096Ready::new(Slots4096Kind::Peer4096)
            .unwrap()
            .run()
            .unwrap(),
        77
    );
}

use crate::heap_set_gate::{FixedSetPreflight, SetFixture as SetKind, prepare_fixed_set_physical};
struct SetReady {
    preflight: FixedSetPreflight,
}
impl SetReady {
    fn new(kind: SetKind) -> Result<Self> {
        let preflight = prepare_fixed_set_physical(kind)?;
        if preflight.kind() != kind {
            return Err("fixed set physical kind differs".into());
        }
        let ready = Self { preflight };
        ready.check()?;
        Ok(ready)
    }
    fn check(&self) -> Result<()> {
        let artifact = self.preflight.artifact();
        if artifact.is_set_public_candidate()
            || !artifact.inner.set_mode
            || artifact.inner.is_public_candidate()
            || artifact.inner.tier() != rable_mir::heap_map_graph::HeapMapTier::Slots8
        {
            return Err("fixed set private machine mode differs".into());
        }
        artifact.check()
    }
    fn run(self) -> Result<u8> {
        self.check()?;
        let f = &self.preflight.artifact().inner;
        // All 15 exact full/short Set histories have been matched against
        // this retained original. Only this descriptor receives mode0500.
        f.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        if let Err(e) = f.check_mode(0o500) {
            let _ = f
                .original
                .set_permissions(fs::Permissions::from_mode(0o400));
            return Err(e);
        }
        let actual = run_original(ExactPhysical::Set(&self));
        let unchanged = f.check_mode(0o500);
        f.original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        unchanged?;
        self.check()?;
        let status = actual?;
        if status != self.preflight.kind().normal() {
            return Err(format!("fixed set normal child exit differs: {status}"));
        }
        Ok(status)
    }
}

#[test]
fn private_heap_set_physical_both_preflight_without_launch() {
    for kind in [SetKind::Collision, SetKind::Refill] {
        let ready = SetReady::new(kind).unwrap();
        ready.check().unwrap();
        let f = &ready.preflight.artifact().inner;
        assert_eq!(
            f.original.metadata().unwrap().permissions().mode() & 0o7777,
            0o400
        );
        assert_eq!(
            fs::metadata(&f.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
    }
}

#[test]
fn private_heap_set_physical_rejects_replaced_changed_wrong_mode_or_link_without_launch() {
    let ready = SetReady::new(SetKind::Collision).unwrap();
    let f = &ready.preflight.artifact().inner;
    let sibling = f.directory.path().join("retained-link");
    fs::hard_link(&f.path, &sibling).unwrap();
    assert!(ready.check().is_err());
    fs::remove_file(&sibling).unwrap();
    ready.check().unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(ready.check().is_err());
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    ready.check().unwrap();
    let old = f.directory.path().join("retained-original");
    fs::rename(&f.path, &old).unwrap();
    fs::copy(&old, &f.path).unwrap();
    assert_eq!(fs::read(&f.path).unwrap(), f.bytes);
    assert!(ready.check().is_err());

    let ready = SetReady::new(SetKind::Refill).unwrap();
    let f = &ready.preflight.artifact().inner;
    let last = f.bytes.len() - 1;
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut write = fs::OpenOptions::new().write(true).open(&f.path).unwrap();
    write.seek(std::io::SeekFrom::Start(last as u64)).unwrap();
    write.write_all(&[f.bytes[last] ^ 1]).unwrap();
    drop(write);
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert_eq!(fs::metadata(&f.path).unwrap().len(), f.bytes.len() as u64);
    assert!(ready.check().is_err());
}

#[test]
#[ignore = "explicit controlled Linux typed HashSet i16/bool collision fixture; no default launch"]
fn private_heap_set_i16_bool_collision_native_after_exact_gate() {
    assert_eq!(SetReady::new(SetKind::Collision).unwrap().run().unwrap(), 1);
}

#[test]
#[ignore = "explicit controlled Linux typed HashSet u8/u64 refill fixture; no default launch"]
fn private_heap_set_u8_u64_refill_native_after_exact_gate() {
    assert_eq!(SetReady::new(SetKind::Refill).unwrap().run().unwrap(), 1);
}
