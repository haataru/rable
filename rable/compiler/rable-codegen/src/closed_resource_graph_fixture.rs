//! Private proof-bound numeric resource graph candidate. Shares the fixed
//! journal's role lowering and relocation/frame capture. The model-only
//! test API has no path; the production gate retains and checks its own image.
use super::*;
use rable_logic::PreparedBoundedResourceGraph;
use rable_semantics::{
    ResourceGraphFrame, ResourceGraphObservation, ResourceGraphResult, ResourceGraphReturnOrigin,
    ResourceGraphSite, ResourceGraphTarget, model_closed_resource_graph_elf,
};

const GRAPH_FRAME_LIMIT: u32 = 4096;

// Derive the precise caller import set from the sealed reachable schedules,
// not an outside symbol list. The one literal-zero reserve rule still
// queries actual capacity but cannot call Grow. The existing compiler-owned
// support object has the same fixed no-std storage-only capabilities.
fn storage_imports(
    graph: &PreparedBoundedResourceGraph<'_, '_>,
) -> Result<BTreeSet<usize>, String> {
    let prepared = graph.prepared_plan();
    let plan = prepared.verified_plan().plan();
    let mut needed = BTreeSet::new();
    for &function in graph.reachable_functions() {
        let frame = plan
            .frames()
            .get(function)
            .ok_or("missing checked resource frame")?;
        let order = prepared
            .frame_schedule(function)
            .ok_or("missing checked resource schedule")?;
        for &block in order {
            for op in &frame
                .blocks
                .get(block)
                .ok_or("missing checked resource block")?
                .instructions
            {
                match op {
                    ex::Instruction::Create { .. } => {
                        needed.insert(Primitive::New.index());
                    }
                    ex::Instruction::ReserveTo { capacity, .. } => {
                        needed.insert(Primitive::Cap.index());
                        if *capacity != ex::ScalarOperand::U64(0) {
                            needed.insert(Primitive::Grow.index());
                        }
                    }
                    ex::Instruction::Push { .. } => {
                        needed.insert(Primitive::Push.index());
                    }
                    ex::Instruction::Len { .. } => {
                        needed.insert(Primitive::Len.index());
                    }
                    ex::Instruction::At { .. } => {
                        needed.insert(Primitive::Read.index());
                    }
                    ex::Instruction::Retire { .. } => {
                        needed.insert(Primitive::Release.index());
                    }
                    ex::Instruction::Copy { .. }
                    | ex::Instruction::Binary { .. }
                    | ex::Instruction::Not { .. }
                    | ex::Instruction::Transfer { .. }
                    | ex::Instruction::Call(_) => (),
                }
            }
        }
    }
    if needed.is_empty() {
        return Err("closed graph has no resource storage operation".into());
    }
    // Every selected machine primitive is from the exact authenticated
    // semantic need set (which may include independently proved dead
    // functions or conservative growth needs not used in this closure).
    if needed.iter().any(|&i| {
        !prepared
            .required_primitives()
            .contains(&PRIMITIVES[i].requirement())
    }) {
        return Err("resource graph primitive differs from sealed preparation".into());
    }
    Ok(needed)
}

fn graph_object(
    graph: &PreparedBoundedResourceGraph<'_, '_>,
) -> Result<(Vec<u8>, Vec<Captured<u16>>), String> {
    let prepared = graph.prepared_plan();
    let plan = prepared.verified_plan().plan();
    let reachable = graph.reachable_functions();
    if reachable.is_empty()
        || reachable.len() > 64
        || !reachable.contains(&plan.entry())
        || reachable.windows(2).any(|p| p[0] >= p[1])
    {
        return Err("invalid sealed resource graph closure".into());
    }
    let needed = storage_imports(graph)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-resource-graph", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    // Source function indices are the only identities. Gaps denote
    // independently proved but unused functions, not additional entry
    // points. Generate names ourselves, never import source identifiers.
    let mut functions = vec![None; plan.frames().len()];
    let mut signatures = vec![None; plan.frames().len()];
    let mut names = vec![None; plan.frames().len()];
    for &i in reachable {
        let frame = plan
            .frames()
            .get(i)
            .ok_or("missing sealed resource graph frame")?;
        let id = u16::try_from(i).map_err(|_| "resource graph id overflow")?;
        if i >= 64 || frame.params.len() > 2 || graph.frame_bound(i).is_none() {
            return Err("unsupported numeric resource graph ABI".into());
        }
        let is_entry = i == plan.entry();
        let symbol = if is_entry {
            "rable_main".to_owned()
        } else {
            format!("rable_resource_fn_{id}")
        };
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![ir::AbiParam::new(I64); frame.params.len()];
        signature.returns.push(ir::AbiParam::new(I64));
        let linkage = if is_entry {
            Linkage::Export
        } else {
            Linkage::Local
        };
        let function = module
            .declare_function(&symbol, linkage, &signature)
            .map_err(|e| e.to_string())?;
        functions[i] = Some((id, function));
        signatures[i] = Some(signature);
        names[i] = Some(symbol);
    }
    let mut runtime_ids = [None; 7];
    for &i in &needed {
        let (name, nargs) = PRIMITIVES[i].runtime();
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); nargs];
        sig.returns.push(ir::AbiParam::new(I64));
        runtime_ids[i] = Some(
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| e.to_string())?,
        );
    }

    let mut captured = Vec::new();
    for &i in reachable {
        let frame = &plan.frames()[i];
        let (kind, id) = functions[i].ok_or("missing numeric resource graph definition")?;
        let signature = signatures[i].as_ref().ok_or("missing graph signature")?;
        let name = names[i]
            .as_deref()
            .ok_or("missing generated graph symbol")?;
        let order = prepared
            .frame_schedule(i)
            .ok_or("missing checked graph schedule")?;
        let mut ctx = module.make_context();
        ctx.func = ir::Function::with_name_signature(
            ir::UserFuncName::user(0, id.as_u32()),
            signature.clone(),
        );
        let tags = lower_frame(
            &mut module,
            &mut ctx,
            frame,
            plan.frames(),
            order,
            &functions,
            &runtime_ids,
        )?;
        let before = ctx.func.clone();
        ctx.verify(module.isa()).map_err(|e| e.to_string())?;
        module
            .define_function(id, &mut ctx)
            .map_err(|e| e.to_string())?;
        let code = ctx.compiled_code().ok_or("missing compiled graph frame")?;
        let capture = capture(kind, name, frame, order, &before, code, &tags)?;
        if capture.frame_size > GRAPH_FRAME_LIMIT || !capture.frame_size.is_multiple_of(16) {
            return Err("unsupported bounded machine resource frame geometry".into());
        }
        captured.push(capture);
    }
    let object = module.finish().emit().map_err(|e| e.to_string())?;
    let imports = needed
        .into_iter()
        .map(|i| PRIMITIVES[i].runtime().0)
        .collect();
    buffer_link::validate_object(&object, &imports, &["rable_main"].into())?;
    for capture in &captured {
        capture.bind(&object, false)?;
    }
    Ok((object, captured))
}

fn graph_frame(
    captured: Captured<u16>,
    frame: &ex::FramePlan,
) -> Result<ResourceGraphFrame, String> {
    let result = match frame.result {
        rp::ResultMode::Unit => ResourceGraphResult::Unit,
        rp::ResultMode::Scalar(ty) => ResourceGraphResult::Scalar(match ty {
            rp::ScalarType::U8 => ResourceFixtureRole::U8,
            rp::ScalarType::U64 => ResourceFixtureRole::U64,
            rp::ScalarType::Bool => ResourceFixtureRole::Bool,
        }),
        rp::ResultMode::Owner => ResourceGraphResult::Owner,
    };
    let return_origin = match frame.return_identity {
        None => None,
        Some(ex::ReturnIdentity::Fresh) => Some(ResourceGraphReturnOrigin::Fresh),
        Some(ex::ReturnIdentity::TransferParam(slot)) => {
            Some(ResourceGraphReturnOrigin::TransferParam(
                u16::try_from(slot.index()).map_err(|_| "graph return formal slot overflow")?,
            ))
        }
    };
    Ok(ResourceGraphFrame {
        function: captured.function,
        frame_size: captured.frame_size,
        slot_offset: captured.slot_offset,
        slot_words: captured.slot_words,
        roles: captured.roles,
        parameter_slots: captured.parameter_slots,
        result,
        return_owner: captured.return_owner,
        return_origin,
        calls: captured
            .calls
            .into_iter()
            .map(|site| {
                Ok(ResourceGraphSite {
                    offset: site.offset,
                    target: match site.target {
                        SiteTarget::Function(id) => ResourceGraphTarget::Function(id),
                        SiteTarget::Primitive(primitive) => {
                            ResourceGraphTarget::Primitive(primitive)
                        }
                        #[cfg(test)]
                        SiteTarget::Ordinary { .. } => {
                            return Err(
                                "ordinary companion is outside legacy resource graph".into()
                            );
                        }
                    },
                    owner: site.owner,
                    block: site.block,
                    instruction: site.instruction,
                    arguments: site.arguments,
                    owner_result: site.owner_result,
                })
            })
            .collect::<Result<Vec<_>, String>>()?,
    })
}

struct PreparedGraphFixture<'g, 'p, 'proof> {
    graph: &'g PreparedBoundedResourceGraph<'p, 'proof>,
    bytes: Vec<u8>,
    entry: u16,
    frames: Vec<ResourceGraphFrame>,
}

pub(super) struct RetainedGraphImage {
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
    device: u64,
    inode: u64,
    file: fs::File,
}

impl RetainedGraphImage {
    pub(super) fn check(&self, bytes: &[u8]) -> Result<(), String> {
        self.check_mode(bytes, 0o400)
    }

    pub(super) fn check_mode(&self, bytes: &[u8], mode: u32) -> Result<(), String> {
        use std::os::unix::fs::{FileExt, MetadataExt};
        let identity = |meta: &fs::Metadata| {
            meta.is_file()
                && meta.dev() == self.device
                && meta.ino() == self.inode
                && meta.nlink() == 1
                && meta.mode() & 0o7777 == mode
                && meta.len() == bytes.len() as u64
        };
        let path_meta = || fs::symlink_metadata(&self.path).map_err(|e| e.to_string());
        let held_meta = || self.file.metadata().map_err(|e| e.to_string());
        if !identity(&path_meta()?)
            || !identity(&held_meta()?)
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
        {
            return Err("retained resource graph changed or escaped its private directory".into());
        }
        let mut actual = vec![0; bytes.len()];
        self.file
            .read_exact_at(&mut actual, 0)
            .map_err(|e| e.to_string())?;
        if actual != bytes || !identity(&path_meta()?) || !identity(&held_meta()?) {
            return Err("retained resource graph changed or escaped its private directory".into());
        }
        Ok(())
    }

    #[cfg(feature = "own-o0-resource-model")]
    fn check_private_directory(&self, directory_file: &fs::File) -> Result<(), String> {
        use std::os::unix::fs::MetadataExt;
        let held = directory_file.metadata().map_err(|why| why.to_string())?;
        let named = fs::symlink_metadata(self.directory.path()).map_err(|why| why.to_string())?;
        if !held.is_dir()
            || !named.is_dir()
            || held.dev() != named.dev()
            || held.ino() != named.ino()
            || held.mode() & 0o7777 != 0o700
            || named.mode() != held.mode()
        {
            return Err("retained resource model private directory differs".into());
        }
        Ok(())
    }

    #[cfg(feature = "own-o0-resource-model")]
    fn readback_and_close(self, bytes: &[u8], directory_file: fs::File) -> Result<Vec<u8>, String> {
        use std::os::unix::fs::FileExt;
        self.check_private_directory(&directory_file)?;
        self.check(bytes)?;
        let mut readback = vec![0; bytes.len()];
        self.file
            .read_exact_at(&mut readback, 0)
            .map_err(|why| why.to_string())?;
        if readback != bytes {
            return Err("retained resource model final byte readback differs".into());
        }
        self.check(bytes)?;
        self.check_private_directory(&directory_file)?;
        let Self {
            directory, file, ..
        } = self;
        drop(file);
        drop(directory_file);
        directory.close().map_err(|why| why.to_string())?;
        Ok(readback)
    }

    pub(super) fn change_mode(&self, bytes: &[u8], from: u32, to: u32) -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        self.check_mode(bytes, from)?;
        self.file
            .set_permissions(fs::Permissions::from_mode(to))
            .map_err(|e| e.to_string())?;
        self.check_mode(bytes, to)
    }

    // Test-only fixed-source physical gate access. These borrow the same
    // original held image and its compiler-owned private directory; they do
    // not create a public or caller-selected process/filename route.
    #[cfg(test)]
    pub(super) fn fixed_test_paths(&self) -> (&Path, &Path) {
        (&self.path, self.directory.path())
    }
}

/// Retain the same original compiler-produced image at mode 0400. Both
/// graph consumers create their own private directory and output name; this
/// helper has no publication, execution or caller-selected input authority.
pub(super) fn retain_graph_image(
    directory: tempfile::TempDir,
    output: &Path,
) -> Result<(RetainedGraphImage, Vec<u8>), String> {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let file = fs::File::open(output).map_err(|e| e.to_string())?;
    file.set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(|e| e.to_string())?;
    let bytes = read_fixture_image(output)?;
    let path = fs::canonicalize(output).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    let image = RetainedGraphImage {
        directory,
        path,
        device: meta.dev(),
        inode: meta.ino(),
        file,
    };
    image.check(&bytes)?;
    Ok((image, bytes))
}
#[cfg(test)]
fn prepare_graph_fixture<'g, 'p, 'proof>(
    graph: &'g PreparedBoundedResourceGraph<'p, 'proof>,
) -> Result<PreparedGraphFixture<'g, 'p, 'proof>, String> {
    // The existing model API does not retain or expose an executable path.
    let (fixture, image) = link_graph_candidate(graph)?;
    drop(image);
    Ok(fixture)
}

// The exact-fixture physical regression may retain the original linked
// image separately; retaining it alone conveys no permission to run it.
#[cfg(test)]
fn link_graph_candidate<'g, 'p, 'proof>(
    graph: &'g PreparedBoundedResourceGraph<'p, 'proof>,
) -> Result<(PreparedGraphFixture<'g, 'p, 'proof>, RetainedGraphImage), String> {
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    link_graph_candidate_in(graph, directory)
}

// Only the internal build gate supplies a same-parent private directory.
// This helper cannot publish or launch the retained image.
fn link_graph_candidate_in<'g, 'p, 'proof>(
    graph: &'g PreparedBoundedResourceGraph<'p, 'proof>,
    directory: tempfile::TempDir,
) -> Result<(PreparedGraphFixture<'g, 'p, 'proof>, RetainedGraphImage), String> {
    let (object, captured) = graph_object(graph)?;
    let plan = graph.prepared_plan().verified_plan().plan();
    let runtime = buffer_link::compile_buffer_runtime(false, false)?;
    let output = directory.path().join("model-only-resource-graph");
    link_parts(&object, Some(&runtime), None, &output)?;
    let (image, bytes) = retain_graph_image(directory, &output)?;
    for capture in &captured {
        capture.bind(&bytes, true)?;
    }
    let frames = captured
        .into_iter()
        .map(|capture| {
            let id = usize::from(capture.function);
            let frame = plan
                .frames()
                .get(id)
                .ok_or("missing exact graph capture frame")?;
            graph_frame(capture, frame)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let entry = u16::try_from(plan.entry()).map_err(|_| "graph entry id overflow")?;
    image.check(&bytes)?;
    Ok((
        PreparedGraphFixture {
            graph,
            bytes,
            entry,
            frames,
        },
        image,
    ))
}

impl PreparedGraphFixture<'_, '_, '_> {
    fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<ResourceGraphObservation, String> {
        if self.frames.len() != self.graph.reachable_functions().len()
            || self
                .frames
                .iter()
                .zip(self.graph.reachable_functions())
                .any(|(frame, &id)| usize::from(frame.function) != id)
            || usize::from(self.entry) != self.graph.entry()
        {
            return Err("resource graph capture differs from immutable closure".into());
        }
        // The raw observer has a global three-response budget. This sealed
        // fixture additionally binds the response extent to its exact
        // graph, while still allowing unused suffixes within that bound.
        if schedule.len() > self.graph.entry_bound().positive_reserve_sites {
            return Err("resource graph allocation schedule budget exceeded".into());
        }
        model_closed_resource_graph_elf(&self.bytes, FUEL, self.entry, &self.frames, schedule)
    }
}

#[path = "closed_resource_graph_check.rs"]
mod check;
#[cfg(test)]
pub(crate) use check::{compare_canonical_mixed_history, compare_canonical_nested_history};

#[path = "closed_resource_graph_build.rs"]
mod build;
pub use build::{ClosedResourceArtifactReport, build_closed_resource_elf};

#[cfg(test)]
#[path = "closed_resource_graph_fixture_cases.rs"]
mod cases;

/// Private fixed-source own O0 link acceptance. The existing immutable
/// graph comparator and original-file retention are used unchanged. This
/// test invokes only the trusted compiler-owned runtime builder/assembler/
/// linker, never a generated child, arbitrary path, or public build route.
#[cfg(test)]
#[test]
#[ignore = "requires separate explicit approval for exact fixed own O0 resource link/model only"]
fn own_o0_fixed_record_builder_link_and_model_no_launch() {
    own_o0_fixed_record_builder_acceptance(false);
}

#[cfg(test)]
#[test]
#[ignore = "requires separate explicit approval for one fixed original own O0 resource normal Linux process"]
fn own_o0_fixed_record_builder_original_linux_once() {
    own_o0_fixed_record_builder_acceptance(true);
}

#[cfg(test)]
fn own_o0_fixed_record_builder_acceptance(physical: bool) {
    use rable_logic::{
        prepare_bounded_resource_graph, prepare_closed_resource_plan, verify_resource_program,
    };
    use rable_mir::resource_program as rp;
    use std::os::unix::fs::PermissionsExt;
    let source = include_str!("../../../tests/spec/resource-record-builder/future-main.rb.txt");
    let program = rp::lower_source(&rable_syntax::parse(source).unwrap()).unwrap();
    let proof = verify_resource_program(&program).unwrap();
    let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let graph = prepare_bounded_resource_graph(&prepared).unwrap();
    let candidate = crate::o0::resource_reloc::Candidate::build(&graph).unwrap();
    candidate.check(&graph).unwrap();
    let retained_object = candidate.object().to_vec();
    // Same compiler-owned storage-only runtime as the existing graph gate.
    let runtime = buffer_link::compile_buffer_runtime(false, false).unwrap();
    candidate.validate_fixed_runtime(&runtime).unwrap();
    let directory = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .unwrap();
    let output = directory.path().join("fixed-own-o0-record-model-only");
    assert!(!output.exists());
    link_parts(candidate.object(), Some(&runtime), None, &output).unwrap();
    let (image, bytes) = retain_graph_image(directory, &output).unwrap();
    candidate.bind_linked_image(&bytes).unwrap();
    let fixture = PreparedGraphFixture {
        graph: &graph,
        bytes,
        entry: u16::try_from(graph.entry()).unwrap(),
        frames: candidate.frames().to_vec(),
    };
    let width = graph.entry_bound().positive_reserve_sites;
    assert!(width <= 3);
    let count = 1usize << width;
    let mut exits = BTreeSet::new();
    let mut events = 0usize;
    let mut consumed = 0usize;
    let mut retired = 0usize;
    let mut accepted = 0usize;
    for mask in 0..count {
        let schedule = (0..width)
            .rev()
            .map(|bit| {
                if mask & (1usize << bit) == 0 {
                    ResourceFixtureAllocation::Denied
                } else {
                    ResourceFixtureAllocation::Available
                }
            })
            .collect::<Vec<_>>();
        image.check(&fixture.bytes).unwrap();
        candidate.bind_linked_image(&fixture.bytes).unwrap();
        let history = check::check_history(&fixture, &schedule)
            .unwrap_or_else(|why| panic!("own O0 fixed record history {mask}/{count}: {why}"));
        image.check(&fixture.bytes).unwrap();
        candidate.bind_linked_image(&fixture.bytes).unwrap();
        exits.insert(history.result);
        events += history.events.len();
        consumed += history.consumed;
        retired += history.retired.len();
        accepted += history.accepted.len();
        if mask + 1 == count {
            assert_eq!(history.result, 42);
        }
    }
    image.check(&fixture.bytes).unwrap();
    assert_eq!(candidate.object(), retained_object);
    assert_eq!(
        (count, exits, events, consumed, retired, accepted),
        (8, [20, 21, 22, 42].into(), 274, 14, 12, 14)
    );
    println!(
        "own O0 exact fixed record ELF: {count} histories, {events} source/role/machine events, {consumed} allocations, {retired} retired owners, {accepted} returned acceptances, {} retained bytes; model preflight does not launch",
        fixture.bytes.len()
    );
    if physical {
        // Exactly the same retained image as all eight checked histories.
        // Normal all-available expectation only; no physical allocator-denial
        // injection or claim about the actual allocator's event chronology.
        candidate.bind_linked_image(&fixture.bytes).unwrap();
        image.check(&fixture.bytes).unwrap();
        image.change_mode(&fixture.bytes, 0o400, 0o500).unwrap();
        let result = run_fixed_own_o0_original(&image, &fixture.bytes);
        let restore = image.change_mode(&fixture.bytes, 0o500, 0o400);
        restore.unwrap();
        candidate.bind_linked_image(&fixture.bytes).unwrap();
        image.check(&fixture.bytes).unwrap();
        assert_eq!(result.unwrap(), 42);
        println!(
            "own O0 fixed record original Linux normal exit 42, empty stdout/stderr, same inode and bytes restored to 0400"
        );
    }
}

/// Private fixed original runner. Called only after exact full model
/// preflight above, no externally supplied filename, executable, arguments,
/// environment, resource limit, or allocator controls. No host execution in
/// the default test suite or the separately labelled no-launch test.
#[cfg(test)]
pub(super) fn run_fixed_own_o0_original(
    image: &RetainedGraphImage,
    bytes: &[u8],
) -> Result<u8, String> {
    use std::{
        io::Read,
        os::{
            fd::AsRawFd,
            unix::{
                fs::{MetadataExt, PermissionsExt},
                process::CommandExt,
            },
        },
        process::{Command, Stdio},
        time::{Duration, Instant},
    };
    fn io(e: std::io::Error) -> String {
        e.to_string()
    }
    image.check_mode(bytes, 0o500)?;
    let (path, parent) = image.fixed_test_paths();
    let directory = fs::File::open(parent).map_err(io)?;
    let before = directory.metadata().map_err(io)?;
    let directory_check = || -> Result<(), String> {
        let live = fs::symlink_metadata(parent).map_err(io)?;
        let held = directory.metadata().map_err(io)?;
        let same = |m: &fs::Metadata| {
            m.is_dir()
                && m.dev() == before.dev()
                && m.ino() == before.ino()
                && m.uid() == before.uid()
                && m.gid() == before.gid()
                && m.nlink() == before.nlink()
                && m.permissions().mode() & 0o7777 == 0o700
        };
        let inventory = fs::read_dir(parent)
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(io)?;
        if !same(&live)
            || !same(&held)
            || fs::canonicalize(parent).map_err(io)? != parent
            || inventory.len() != 1
            || inventory[0]
                != path
                    .file_name()
                    .ok_or("fixed own O0 missing original file name")?
        {
            return Err("fixed own O0 resource private directory/inventory differs".into());
        }
        Ok(())
    };
    directory_check()?;
    let fd = image.file.as_raw_fd();
    let cwd = directory.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err("fixed own O0 resource retained descriptor geometry differs".into());
    }
    #[repr(C)]
    struct Limit {
        current: u64,
        maximum: u64,
    }
    unsafe extern "C" {
        fn setrlimit(resource: i32, limit: *const Limit) -> i32;
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        fn fchdir(fd: i32) -> i32;
        fn umask(mask: u32) -> u32;
    }
    let mut command = Command::new(format!("/proc/self/fd/{fd}"));
    command
        .env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    // SAFETY: Linux x86-64 child-only async-signal-safe calls. The held
    // original read-only file and directory are bound to exact same-image
    // model evidence; only the child clears CLOEXEC for this descriptor.
    unsafe {
        command.pre_exec(move || {
            for (resource, bound) in [(0, 1), (1, 0), (4, 0), (9, 64 * 1024 * 1024)] {
                let limit = Limit {
                    current: bound,
                    maximum: bound,
                };
                if setrlimit(resource, &limit) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            umask(0o077);
            if fchdir(cwd) != 0 || fcntl(fd, 2, 0i32) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut process = command.spawn().map_err(io)?;
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = loop {
        if Instant::now() >= deadline {
            let _ = process.kill();
            process.wait().map_err(io)?;
            return Err("fixed own O0 resource child deadline exceeded".into());
        }
        match process.try_wait() {
            Ok(Some(status)) => {
                break status
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or("fixed own O0 resource child abnormal exit")?;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = process.kill();
                process.wait().map_err(io)?;
                return Err(io(e));
            }
        }
    };
    let mut byte = [0u8; 1];
    if process
        .stdout
        .take()
        .ok_or("fixed own O0 resource stdout absent")?
        .read(&mut byte)
        .map_err(io)?
        != 0
        || process
            .stderr
            .take()
            .ok_or("fixed own O0 resource stderr absent")?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err("fixed own O0 resource unexpected stdout/stderr".into());
    }
    directory_check()?;
    image.check_mode(bytes, 0o500)?;
    Ok(status)
}

#[cfg(test)]
#[path = "closed_resource_own_model.rs"]
mod own_model;
#[cfg(test)]
pub(crate) use own_model::{FixedMixedModel, FixedRecordModel};

#[cfg(feature = "own-o0-resource-model")]
#[path = "closed_resource_graph_own_report.rs"]
mod own_report;
#[cfg(feature = "own-o0-resource-model")]
pub use own_report::{
    OwnO0ByteResourceHistory, OwnO0ByteResourceLinkedArtifact, OwnO0ByteResourceModelReport,
    OwnO0ByteResourceOutcome, compile_experimental_own_byte_resource_linked,
    validate_experimental_own_byte_resource_model,
};
