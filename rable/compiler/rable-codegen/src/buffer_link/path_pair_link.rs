//! Private four-object link metadata, no public compiler route or launch.
use super::path_pair_preparation as fixed;
use super::*;
use crate::mini_compiler_fixture::{MiniPathHelpers, build_mini_path_helpers};
use cranelift_object::object::{Endianness, RelocationKind, RelocationTarget, SectionIndex};
use rable_semantics::{
    PathImageBufferStateRange, PathImageMachineCall, PathImageMachineCatalog,
    PathImageMachineOrigin, PathImageMachinePlan, PathImageMachineRange,
    authenticate_path_image_machine_catalog,
};
use std::io::{Read, Write};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt};

type Obj<'a> = ElfFile64<'a, Endianness>;
const MAX_IMAGE: usize = 16 * 1024 * 1024;
const O_NOFOLLOW: i32 = 0o400000;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PathFunctionRange {
    pub name: String,
    pub start: u64,
    pub end: u64,
    pub global: bool,
    pub origin: &'static str,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PathImportCall {
    pub caller: String,
    pub callee: String,
    pub instruction: u64,
    pub return_to: u64,
    pub origin: &'static str,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PathLinkMetadata {
    pub functions: Vec<PathFunctionRange>,
    pub import_calls: Vec<PathImportCall>,
    pub exit_pc: u64,
    pub buffer_state: PathImageBufferStateRange,
    // Internal explicit relocation fields are excluded from byte
    // comparison; their final target semantics remain part of the decoded
    // same-image observer, not a fully verified linker claim.
    pub internal_relocations: usize,
}

impl PathLinkMetadata {
    fn machine_plan(&self) -> Result<PathImageMachinePlan, String> {
        let origin = |name| match name {
            "start" => Ok(PathImageMachineOrigin::Startup),
            "driver" => Ok(PathImageMachineOrigin::Driver),
            "runtime" => Ok(PathImageMachineOrigin::Runtime),
            "ordinary" => Ok(PathImageMachineOrigin::Ordinary),
            _ => Err("unknown path image object origin".to_string()),
        };
        let functions = self
            .functions
            .iter()
            .map(|r| {
                Ok(PathImageMachineRange {
                    name: r.name.clone(),
                    start: r.start,
                    end: r.end,
                    global: r.global,
                    origin: origin(r.origin)?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let import_calls = self
            .import_calls
            .iter()
            .map(|c| {
                Ok(PathImageMachineCall {
                    caller: c.caller.clone(),
                    callee: c.callee.clone(),
                    instruction: c.instruction,
                    return_to: c.return_to,
                    origin: origin(c.origin)?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(PathImageMachinePlan {
            functions,
            import_calls,
            exit_pc: self.exit_pc,
            buffer_state: self.buffer_state,
        })
    }
}
#[derive(Clone)]
struct Func {
    start: u64,
    size: u64,
    section: SectionIndex,
    global: bool,
}
fn funcs(file: &Obj<'_>) -> Result<BTreeMap<String, Func>, String> {
    let mut result = BTreeMap::new();
    for sym in file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text && s.size() != 0)
    {
        let name = sym.name().map_err(|why| why.to_string())?;
        let section = sym.section_index().ok_or("missing function section")?;
        let text = file
            .section_by_index(section)
            .map_err(|why| why.to_string())?;
        let size = sym.size();
        if name.is_empty()
            || text.kind() != SectionKind::Text
            || text
                .data_range(sym.address(), size)
                .map_err(|why| why.to_string())?
                .is_none()
            || result
                .insert(
                    name.to_string(),
                    Func {
                        start: sym.address(),
                        size,
                        section,
                        global: sym.is_global(),
                    },
                )
                .is_some()
        {
            return Err("invalid/duplicate exact function identity".into());
        }
    }
    Ok(result)
}

fn body<'a>(file: &Obj<'a>, f: &Func) -> Result<&'a [u8], String> {
    file.section_by_index(f.section)
        .map_err(|why| why.to_string())?
        .data_range(f.start, f.size)
        .map_err(|why| why.to_string())?
        .ok_or_else(|| "missing exact function bytes".into())
}
fn le(bytes: &[u8], offset: usize, n: usize) -> Result<u64, String> {
    let end = offset.checked_add(n).ok_or("header offset overflow")?;
    let mut word = [0u8; 8];
    word.get_mut(..n)
        .ok_or("word size")?
        .copy_from_slice(bytes.get(offset..end).ok_or("truncated image header")?);
    Ok(u64::from_le_bytes(word))
}
fn check_image_header(bytes: &[u8], entry: u64) -> Result<(), String> {
    if bytes.len() > MAX_IMAGE
        || bytes.get(..7) != Some(b"\x7fELF\x02\x01\x01")
        || le(bytes, 16, 2)? != 2
        || le(bytes, 18, 2)? != 62
        || le(bytes, 24, 8)? != entry
        || le(bytes, 52, 2)? != 64
        || le(bytes, 54, 2)? != 56
    {
        return Err("wrong exact static path image header".into());
    }
    let off = usize::try_from(le(bytes, 32, 8)?).map_err(|_| "program header offset")?;
    let n = le(bytes, 56, 2)? as usize;
    if n == 0 || n > 32 {
        return Err("path program header budget".into());
    }
    let mut stack = false;
    let mut executable = false;
    for i in 0..n {
        let at = off.checked_add(i * 56).ok_or("program header overflow")?;
        let p = bytes
            .get(at..at.checked_add(56).ok_or("program header extent")?)
            .ok_or("truncated program header")?;
        let kind = le(p, 0, 4)?;
        let flags = le(p, 4, 4)?;
        if matches!(kind, 2 | 3 | 7) {
            return Err("unexpected dynamic/interpreted/TLS path image".into());
        }
        if kind == 0x6474e551 {
            if stack || flags != 6 {
                return Err("path image stack must be unique non-executable RW".into());
            }
            stack = true;
        }
        if kind == 1 {
            let from = le(p, 8, 8)?;
            let addr = le(p, 16, 8)?;
            let filesz = le(p, 32, 8)?;
            let memsz = le(p, 40, 8)?;
            if filesz > memsz
                || from
                    .checked_add(filesz)
                    .is_none_or(|end| end > bytes.len() as u64)
                || addr.checked_add(memsz).is_none()
                || flags & 3 == 3
            {
                return Err("invalid/writable-executable path LOAD".into());
            }
            executable |= flags == 5 && entry >= addr && entry < addr + filesz;
        }
    }
    if !stack || !executable {
        return Err("missing exact path stack/entry mapping".into());
    }
    Ok(())
}

fn inspect_object(
    original: &Obj<'_>,
    linked: &Obj<'_>,
    origin: &'static str,
    expected_imports: &BTreeSet<&str>,
    linked_funcs: &BTreeMap<String, Func>,
    meta: &mut PathLinkMetadata,
) -> Result<(), String> {
    let functions = funcs(original)?;
    let mut imports = BTreeSet::new();
    for (name, f) in &functions {
        let dest = linked_funcs
            .get(name)
            .ok_or_else(|| format!("linked function missing: {name}"))?;
        if dest.size != f.size || dest.global != f.global {
            return Err("linked path function shape differs".into());
        }
        let section = original
            .section_by_index(f.section)
            .map_err(|why| why.to_string())?;
        let offset = f
            .start
            .checked_sub(section.address())
            .ok_or("function offset")?;
        let end = offset.checked_add(f.size).ok_or("function extent")?;
        let mut wanted = body(original, f)?.to_vec();
        let actual = body(linked, dest)?;
        let mut last = 0;
        for (off, r) in section
            .relocations()
            .filter(|(off, _)| *off >= offset && *off < end)
        {
            let at = usize::try_from(off - offset).map_err(|_| "relocation offset")?;
            let width = usize::from(r.size() / 8);
            if !matches!(r.size(), 32 | 64)
                || r.has_implicit_addend()
                || !matches!(
                    r.kind(),
                    RelocationKind::Relative
                        | RelocationKind::PltRelative
                        | RelocationKind::Absolute
                )
                || at < last
                || at.checked_add(width).is_none_or(|e| e > wanted.len())
            {
                return Err("unadmitted/overlapping path text relocation".into());
            }
            last = at + width;
            let external = match r.target() {
                RelocationTarget::Symbol(id) => {
                    let symbol = original
                        .symbol_by_index(id)
                        .map_err(|why| why.to_string())?;
                    if symbol.is_undefined() {
                        Some(symbol.name().map_err(|why| why.to_string())?)
                    } else {
                        None
                    }
                }
                RelocationTarget::Section(id) => {
                    original
                        .section_by_index(id)
                        .map_err(|why| why.to_string())?;
                    None
                }
                _ => return Err("unadmitted path relocation target".into()),
            };
            if let Some(target) = external {
                if !expected_imports.contains(target)
                    || at == 0
                    || width != 4
                    || r.addend() != -4
                    || !matches!(
                        r.kind(),
                        RelocationKind::Relative | RelocationKind::PltRelative
                    )
                    || wanted.get(at - 1..at + 4) != Some(&[0xe8, 0, 0, 0, 0])
                    || actual.get(at - 1) != Some(&0xe8)
                {
                    return Err(format!(
                        "path import not exact direct call: {name}->{target}"
                    ));
                }
                let callee = linked_funcs
                    .get(target)
                    .filter(|f| f.global)
                    .ok_or("import target not exact global function")?;
                let return_to = dest
                    .start
                    .checked_add((at + 4) as u64)
                    .ok_or("call extent")?;
                let disp = i32::from_le_bytes(
                    actual[at..at + 4]
                        .try_into()
                        .map_err(|_| "call displacement")?,
                );
                if return_to.checked_add_signed(i64::from(disp)) != Some(callee.start) {
                    return Err("linked path import target differs".into());
                }
                imports.insert(target);
                meta.import_calls.push(PathImportCall {
                    caller: name.clone(),
                    callee: target.into(),
                    instruction: return_to.checked_sub(5).ok_or("call instruction address")?,
                    return_to,
                    origin,
                });
            } else {
                meta.internal_relocations += 1;
            }
            wanted[at..at + width].copy_from_slice(&actual[at..at + width]);
        }
        if wanted != actual {
            return Err(format!(
                "linked path function changed beyond relocation fields: {name}"
            ));
        }
        meta.functions.push(PathFunctionRange {
            name: name.clone(),
            start: dest.start,
            end: dest.start.checked_add(dest.size).ok_or("linked extent")?,
            global: dest.global,
            origin,
        });
    }
    if &imports != expected_imports {
        return Err("object import call coverage differs".into());
    }
    Ok(())
}

const ROOTS: [&str; 2] = ["rable_mini_path_prepare", "rable_mini_path_word_at"];
fn capture(
    objects: [&[u8]; 4],
    image: &[u8],
    ordinary_functions: &[u16],
) -> Result<PathLinkMetadata, String> {
    let linked = Obj::parse(image).map_err(|why| why.to_string())?;
    if linked.kind() != ObjectKind::Executable
        || linked.architecture() != Architecture::X86_64
        || !linked.is_little_endian()
        || linked.dynamic_symbols().next().is_some()
        || linked
            .symbols()
            .any(|s| s.is_weak() || (s.is_undefined() && s.index().0 != 0))
    {
        return Err("linked path image is not closed static x86-64".into());
    }
    let catalog = funcs(&linked)?;
    check_image_header(
        image,
        catalog.get("_start").ok_or("missing exact start")?.start,
    )?;
    let imports = [
        ["rable_path_pair_handoff"].into(),
        fixed::driver_imports(),
        BTreeSet::new(),
        BTreeSet::new(),
    ];
    let exports = [
        ["_start"].into(),
        ["rable_path_pair_handoff"].into(),
        fixed::exports(),
        ROOTS.into(),
    ];
    let mut states = linked
        .symbols()
        .filter(|s| s.name() == Ok("rable_path_buffer_state"));
    let state = states.next().ok_or("missing path buffer state")?;
    let section = linked
        .section_by_index(
            state
                .section_index()
                .ok_or("missing path buffer state section")?,
        )
        .map_err(|why| why.to_string())?;
    let data = section
        .data_range(state.address(), state.size())
        .map_err(|why| why.to_string())?
        .ok_or("missing path buffer state bytes")?;
    if states.next().is_some()
        || !state.is_global()
        || !state.is_definition()
        || state.kind() != SymbolKind::Data
        || section.kind() != SectionKind::Data
        || section.align() < 8
        || !state.address().is_multiple_of(8)
        || state.size() != 520
        || data.len() != 520
        || data[..512].iter().any(|b| *b != 0)
        || data[512..] != 1u64.to_le_bytes()
    {
        return Err("linked path buffer state identity differs".into());
    }
    let buffer_state = PathImageBufferStateRange {
        start: state.address(),
        end: state
            .address()
            .checked_add(520)
            .ok_or("path state extent")?,
    };
    let mut meta = PathLinkMetadata {
        functions: vec![],
        import_calls: vec![],
        exit_pc: 0,
        buffer_state,
        internal_relocations: 0,
    };
    for (idx, origin) in ["start", "driver", "runtime", "ordinary"]
        .into_iter()
        .enumerate()
    {
        if idx == 2 {
            validate_object_mode(
                objects[idx],
                &imports[idx],
                &exports[idx],
                ObjectMode::PathPair,
            )?;
        } else {
            validate_object(objects[idx], &imports[idx], &exports[idx])?;
        }
        let original = Obj::parse(objects[idx]).map_err(|why| why.to_string())?;
        if idx == 3 {
            let expected: BTreeSet<_> = ordinary_functions
                .iter()
                .map(|id| format!("rable_fn_{id}"))
                .collect();
            let local: BTreeSet<_> = funcs(&original)?
                .into_iter()
                .filter(|(_, f)| !f.global)
                .map(|(name, _)| name)
                .collect();
            if ordinary_functions.len() != expected.len() || local != expected {
                return Err("ordinary private helper local closure differs".into());
            }
        }
        inspect_object(
            &original,
            &linked,
            origin,
            &imports[idx],
            &catalog,
            &mut meta,
        )?;
    }
    meta.functions.sort_by_key(|r| r.start);
    if meta.functions.windows(2).any(|p| p[0].end > p[1].start)
        || meta.functions.len() != catalog.len()
    {
        return Err("linked function identity inventory overlaps or differs".into());
    }
    let mut handoffs = meta.import_calls.iter().filter(|c| c.origin == "start");
    let handoff = handoffs
        .next()
        .ok_or("missing exact startup handoff call")?;
    let start = catalog.get("_start").ok_or("missing startup range")?;
    if handoffs.next().is_some()
        || handoff.caller != "_start"
        || handoff.callee != "rable_path_pair_handoff"
    {
        return Err("wrong startup handoff call inventory".into());
    }
    let at = usize::try_from(
        handoff
            .return_to
            .checked_sub(start.start)
            .ok_or("startup return offset")?,
    )
    .map_err(|_| "startup return offset")?;
    // mov RAX,RDI; mov 60,EAX; syscall; ud2. Exact sole exit site.
    if body(&linked, start)?.get(at..)
        != Some(&[0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b])
    {
        return Err("startup return/exit suffix differs".into());
    }
    meta.exit_pc = handoff.return_to.checked_add(8).ok_or("startup exit PC")?;
    meta.import_calls.sort_by_key(|c| c.instruction);
    if meta
        .import_calls
        .windows(2)
        .any(|p| p[0].instruction == p[1].instruction)
    {
        return Err("duplicate path import call site".into());
    }
    Ok(meta)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct HeldIdentity {
    dev: u64,
    ino: u64,
    uid: u32,
    mode: u32,
    len: u64,
    nlink: u64,
}
impl HeldIdentity {
    fn from(meta: &fs::Metadata) -> Self {
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            uid: meta.uid(),
            mode: meta.mode(),
            len: meta.len(),
            nlink: meta.nlink(),
        }
    }
    fn with_permissions(self, mode: u32) -> Self {
        Self {
            mode: (self.mode & !0o7777) | mode,
            ..self
        }
    }
}

pub(crate) struct PrivatePathLink {
    directory: tempfile::TempDir,
    canonical_directory: std::path::PathBuf,
    directory_identity: HeldIdentity,
    original: fs::File,
    original_identity: HeldIdentity,
    bytes: Vec<u8>,
    metadata: PathLinkMetadata,
    catalog: PathImageMachineCatalog,
    helpers: MiniPathHelpers,
}

impl PrivatePathLink {
    pub(crate) fn checked_catalog(&self) -> Result<(&[u8], &PathImageMachineCatalog), String> {
        let (bytes, metadata) = self.checked_image()?;
        if self.catalog.plan() != &metadata.machine_plan()? {
            return Err("retained path decode catalog differs from exact link metadata".into());
        }
        Ok((bytes, &self.catalog))
    }
    pub(crate) fn helper_proof(&self) -> &VerifiedProgram {
        self.helpers.proof()
    }
    fn check_with_permissions(&self, mode: u32) -> Result<(), String> {
        let path = self.canonical_directory.join("candidate");
        let expected = self.original_identity.with_permissions(mode);
        let location = || -> Result<(), String> {
            let directory =
                fs::symlink_metadata(self.directory.path()).map_err(|e| e.to_string())?;
            if !directory.is_dir()
                || HeldIdentity::from(&directory) != self.directory_identity
                || fs::canonicalize(self.directory.path()).map_err(|e| e.to_string())?
                    != self.canonical_directory
                || fs::canonicalize(&path).map_err(|e| e.to_string())? != path
                || HeldIdentity::from(&fs::symlink_metadata(&path).map_err(|e| e.to_string())?)
                    != expected
                || HeldIdentity::from(&self.original.metadata().map_err(|e| e.to_string())?)
                    != expected
            {
                return Err("retained path image/directory baseline identity differs".into());
            }
            Ok(())
        };
        location()?;
        let named = fs::OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&path)
            .map_err(|e| e.to_string())?;
        let mut current = vec![0; self.bytes.len()];
        for file in [&self.original, &named] {
            if HeldIdentity::from(&file.metadata().map_err(|e| e.to_string())?) != expected {
                return Err("retained path opened file baseline differs".into());
            }
            file.read_exact_at(&mut current, 0)
                .map_err(|e| e.to_string())?;
            if current != self.bytes
                || HeldIdentity::from(&file.metadata().map_err(|e| e.to_string())?) != expected
            {
                return Err("retained path image bytes or identity differ".into());
            }
        }
        location()
    }
    pub(crate) fn checked_image(&self) -> Result<(&[u8], &PathLinkMetadata), String> {
        self.check_with_permissions(0o400)?;
        Ok((&self.bytes, &self.metadata))
    }

    /// Only the private full-catalog preflight may authorize this exact
    /// retained compiler. No generic executable path or target launch API.
    pub(crate) fn run_fixed_case(
        &self,
        request: &crate::mini_path_fixed_plan::FixedCompilerLaunch<'_>,
    ) -> Result<u8, String> {
        let (cwd, args) = request.authorize(self)?;
        self.checked_catalog()?;
        // Even error/unwind restores the mode on the original descriptor,
        // never chmods a new pathname. Check again after explicit restore.
        struct Refreeze<'a>(&'a fs::File);
        impl Drop for Refreeze<'_> {
            fn drop(&mut self) {
                let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
            }
        }
        let guard = Refreeze(&self.original);
        self.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|why| why.to_string())?;
        let result = self
            .check_with_permissions(0o500)
            .and_then(|()| run_retained_child(&self.original, cwd, args))
            .and_then(|exit| {
                self.check_with_permissions(0o500)?;
                Ok(exit)
            });
        self.original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        drop(guard);
        self.checked_catalog()?;
        result
    }
}

// Linux x86-64 only (this entire module is test-only). No shell/tools or
// path re-resolution: the exec filename denotes the original inherited
// read-only file descriptor. Limits and umask are changed only in the child.
fn run_retained_child(
    file: &fs::File,
    cwd: &fs::File,
    args: [&'static str; 2],
) -> Result<u8, String> {
    use std::os::fd::AsRawFd;
    use std::os::unix::process::CommandExt;
    use std::process::Stdio;
    use std::time::{Duration, Instant};

    #[repr(C)]
    struct Limit {
        current: u64,
        maximum: u64,
    }
    unsafe extern "C" {
        fn setrlimit(resource: i32, limits: *const Limit) -> i32;
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        fn fchdir(fd: i32) -> i32;
        fn umask(mask: u32) -> u32;
    }
    let fd = file.as_raw_fd();
    let cwd_fd = cwd.as_raw_fd();
    if fd < 3 || cwd_fd < 3 || fd == cwd_fd {
        return Err("fixed compiler/directory fd overlaps standard IO or each other".into());
    }
    let mut process = Command::new(format!("/proc/self/fd/{fd}"));
    process
        .args(args)
        .env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    // SAFETY: Linux x86-64 rlimit/umask/fchdir/fcntl constants and ABI below;
    // these calls are async-signal-safe and have no allocation/locks.
    // F_SETFD=2 clears CLOEXEC only in the child for this retained fd.
    unsafe {
        process.pre_exec(move || {
            for (resource, bound) in [
                (0, 2),                 // RLIMIT_CPU, seconds
                (1, 4096),              // RLIMIT_FSIZE, bytes
                (4, 0),                 // RLIMIT_CORE
                (9, 128 * 1024 * 1024), // RLIMIT_AS
            ] {
                let limit = Limit {
                    current: bound,
                    maximum: bound,
                };
                if setrlimit(resource, &limit) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            umask(0o077);
            if fchdir(cwd_fd) != 0 || fcntl(fd, 2, 0i32) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child = process.spawn().map_err(|why| why.to_string())?;
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        if Instant::now() >= deadline {
            let _ = child.kill();
            child.wait().map_err(|why| why.to_string())?;
            return Err("fixed compiler child deadline exceeded".into());
        }
        match child.try_wait() {
            Ok(Some(status)) => {
                return status
                    .code()
                    .and_then(|code| u8::try_from(code).ok())
                    .ok_or_else(|| "fixed compiler child did not exit normally".into());
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(why) => {
                let _ = child.kill();
                child.wait().map_err(|e| e.to_string())?;
                return Err(why.to_string());
            }
        }
    }
}

/// Exact helper object comes only from the fixed source/proof-owned builder.
/// No arbitrary object/source/paths may be provided by a caller.
pub(crate) fn link_private_path_image() -> Result<PrivatePathLink, String> {
    let helpers: MiniPathHelpers = build_mini_path_helpers()?;
    let start = fixed::compile_path_pair_start()?;
    let driver = fixed::compile_path_pair_driver()?;
    let runtime = fixed::compile_path_pair_runtime()?;
    let ordinary = helpers.checked_object();
    let objects = [&start[..], &driver[..], &runtime[..], ordinary];
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let names = ["start.o", "driver.o", "runtime.o", "ordinary.o"];
    for (name, bytes) in names.into_iter().zip(objects) {
        let path = directory.path().join(name);
        let mut f = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)
            .map_err(|e| e.to_string())?;
        f.write_all(bytes).map_err(|e| e.to_string())?;
        f.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
    }
    run(Command::new("ld").current_dir(directory.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "--build-id=none",
        "-e",
        "_start",
        "-o",
        "candidate",
        "start.o",
        "driver.o",
        "runtime.o",
        "ordinary.o",
    ]))?;
    let path = directory.path().join("candidate");
    let original = fs::OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW)
        .open(&path)
        .map_err(|e| e.to_string())?;
    let before_frozen = original.metadata().map_err(|e| e.to_string())?;
    if !before_frozen.is_file()
        || before_frozen.nlink() != 1
        || before_frozen.len() > MAX_IMAGE as u64
        || before_frozen.uid()
            != fs::symlink_metadata(directory.path())
                .map_err(|e| e.to_string())?
                .uid()
        || HeldIdentity::from(&before_frozen)
            != HeldIdentity::from(&fs::symlink_metadata(&path).map_err(|e| e.to_string())?)
    {
        return Err("untrusted initial linked file identity".into());
    }
    original
        .set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(|e| e.to_string())?;
    let mut bytes = vec![];
    (&original)
        .take(MAX_IMAGE as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    for (name, expected) in names.into_iter().zip(objects) {
        if fs::read(directory.path().join(name)).map_err(|e| e.to_string())? != expected {
            return Err("input path object changed during linking".into());
        }
    }
    let metadata = capture(objects, &bytes, helpers.ordinary_functions())?;
    let canonical_directory = fs::canonicalize(directory.path()).map_err(|e| e.to_string())?;
    let dir_meta = fs::symlink_metadata(directory.path()).map_err(|e| e.to_string())?;
    let file_meta = original.metadata().map_err(|e| e.to_string())?;
    let directory_identity = HeldIdentity::from(&dir_meta);
    let original_identity = HeldIdentity::from(&file_meta);
    if !dir_meta.is_dir()
        || dir_meta.mode() & 0o7777 != 0o700
        || !file_meta.is_file()
        || file_meta.mode() & 0o7777 != 0o400
        || file_meta.uid() != dir_meta.uid()
        || file_meta.nlink() != 1
        || file_meta.len() != bytes.len() as u64
        || bytes.len() > MAX_IMAGE
        || original_identity != HeldIdentity::from(&before_frozen).with_permissions(0o400)
    {
        return Err("retained path initial owner/identity/mode/extent differs".into());
    }
    // Exercise negatives on a private memory clone; never alter the held
    // original or execute either image.
    reject_link_tamper(objects, &bytes, helpers.ordinary_functions(), &metadata)?;
    let plan = metadata.machine_plan()?;
    let catalog = authenticate_path_image_machine_catalog(&bytes, &plan)?;
    let result = PrivatePathLink {
        directory,
        canonical_directory,
        directory_identity,
        original,
        original_identity,
        bytes,
        metadata,
        catalog,
        helpers,
    };
    result.checked_image()?;
    Ok(result)
}

fn reject_link_tamper(
    objects: [&[u8]; 4],
    image: &[u8],
    ids: &[u16],
    metadata: &PathLinkMetadata,
) -> Result<(), String> {
    let linked = Obj::parse(image).map_err(|e| e.to_string())?;
    let catalog = funcs(&linked)?;
    let start = catalog
        .get("_start")
        .ok_or("missing startup for tamper checks")?;
    let file_offset = |name: &str, address: u64| -> Result<usize, String> {
        let function = catalog
            .get(name)
            .ok_or("missing function tamper identity")?;
        let section = linked
            .section_by_index(function.section)
            .map_err(|e| e.to_string())?;
        let (offset, size) = section.file_range().ok_or("missing function file range")?;
        let relative = address
            .checked_sub(section.address())
            .ok_or("tamper offset")?;
        if relative >= size {
            return Err("tamper outside function section".into());
        }
        usize::try_from(offset.checked_add(relative).ok_or("tamper file offset")?)
            .map_err(|_| "tamper file index".into())
    };
    let call = metadata
        .import_calls
        .iter()
        .find(|c| c.callee == "rable_mini_path_prepare")
        .ok_or("missing exact prepare import for negative")?;
    for index in [
        file_offset("_start", start.start)?,
        file_offset(&call.caller, call.instruction + 1)?,
    ] {
        let mut wrong = image.to_vec();
        *wrong.get_mut(index).ok_or("tamper outside linked image")? ^= 1;
        if capture(objects, &wrong, ids).is_ok() {
            return Err(
                "link metadata accepted tampered text or direct import displacement".into(),
            );
        }
    }
    Ok(())
}

#[test]
fn private_path_link_retained_exact_four_objects_no_launch() {
    let linked = link_private_path_image().unwrap();
    let (image, metadata) = linked.checked_image().unwrap();
    assert!(image.starts_with(b"\x7fELF"));
    let (same, catalog) = linked.checked_catalog().unwrap();
    assert_eq!(same, image);
    eprintln!(
        "path image {} bytes, {} functions, {} external call sites, {} decoded calls, {} syscall sites, {} excluded text bytes",
        image.len(),
        metadata.functions.len(),
        metadata.import_calls.len(),
        catalog.direct_calls().len(),
        catalog.runtime_syscalls().len(),
        catalog.excluded_text_bytes()
    );
    assert!(!catalog.runtime_syscalls().is_empty());
    assert!(catalog.direct_calls().len() >= catalog.plan().import_calls.len());
    assert!(linked.helper_proof().program().functions.len() > 2);
    let mut invalid = catalog.plan().clone();
    invalid.exit_pc ^= 1;
    assert!(authenticate_path_image_machine_catalog(image, &invalid).is_err());
    let mut invalid = catalog.plan().clone();
    invalid.import_calls.pop();
    assert!(authenticate_path_image_machine_catalog(image, &invalid).is_err());
    for name in ROOTS.into_iter().chain([
        "rable_path_pair_handoff",
        "rable_file_create_new",
        "rable_file_write_from",
        "rable_file_writer_close",
    ]) {
        assert!(metadata.import_calls.iter().any(|s| s.callee == name));
    }
    let path = linked.directory.path().join("candidate");
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(linked.checked_image().is_err());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o4400)).unwrap();
    assert!(linked.checked_image().is_err());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
    linked.checked_image().unwrap();
    let extra = linked.directory.path().join("duplicate-inode");
    fs::hard_link(&path, &extra).unwrap();
    assert!(linked.checked_image().is_err());
    fs::remove_file(extra).unwrap();
    // Removing the extra name restores the original inode; the temporary
    // directory extent may legitimately remain changed, so do not weaken
    // the baseline or resume using this candidate after the negative case.
}

#[path = "path_pair_model_tests.rs"]
mod path_pair_model_tests;
