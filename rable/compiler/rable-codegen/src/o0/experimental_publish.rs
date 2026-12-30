//! Explicit publication of one immutable, already independently modeled
//! ordinary own O0 artifact. A different proof, route, or byte sequence
//! cannot be supplied at this boundary. No producer selection or launch.
use super::experimental::{OwnO0Artifact, OwnO0Error, OwnO0Route};
use rable_logic::VerifiedProgram;
use std::{
    fs::{self, OpenOptions},
    io::{Read, Seek, SeekFrom, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::Path,
};

/// Publication errors are distinct from source admission or model failures.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0PublishError {
    BindingRejected(OwnO0Error),
    OutputRejected(String),
}

impl std::fmt::Display for OwnO0PublishError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BindingRejected(why) => write!(out, "own O0 publication: {why}"),
            Self::OutputRejected(why) => write!(out, "own O0 publication rejected: {why}"),
        }
    }
}

impl std::error::Error for OwnO0PublishError {}

/// Atomically install an explicitly selected ordinary artifact, without
/// replacing any existing path. The artifact can only be obtained through
/// the proof-bound own producer and its route-specific independent model.
/// Recheck that exact proof instance and route before creating a temporary
/// file, and then compare every staged byte before publishing.
///
/// This is a new non-default, Linux x86-64-only ordinary output boundary.
/// It neither admits a new source profile nor executes the generated image.
/// The caller cannot supply replacement ELF bytes, a linker, or a fallback.
pub fn publish_experimental_own_o0(
    artifact: &OwnO0Artifact<'_>,
    proof: &VerifiedProgram,
    route: OwnO0Route,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || {
        artifact.check_binding(proof, route)
    })
}

/// Atomically install an explicitly selected immutable composed typed
/// mutation artifact. Rebind the original prepared proof and exact route
/// before any staging I/O and again immediately before the no-clobber link.
/// No caller bytes, different mode, execution or fallback may enter.
#[cfg(feature = "own-o0-typed-mutation-model")]
pub fn publish_experimental_own_typed_mutation_linked(
    artifact: &super::typed_mutation_model::OwnO0TypedMutationLinkedArtifact<'_>,
    proof: &rable_logic::PreparedComposedMutationMachineLayout<'_>,
    route: super::experimental_effect::OwnO0EffectObjectRoute,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || {
        artifact.check_binding(proof, route)
    })
}
/// Explicit finite model-only publication for the original sealed bounded byte
/// resource graph, not the general resource profile or native readiness.
/// Recheck the same graph, retained runtime, independent readback and all
/// modeled histories before staging and immediately before atomic no-clobber
/// publication. The existing own O0 0755-with-umask policy is used, not a
/// promise of legacy resource mode parity. No generated process or fallback.
#[cfg(feature = "own-o0-resource-model")]
pub fn publish_experimental_own_byte_resource_linked(
    artifact: &crate::OwnO0ByteResourceLinkedArtifact<'_, '_, '_>,
    proof: &rable_logic::PreparedBoundedResourceGraph<'_, '_>,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || artifact.check_binding(proof))
}
/// Explicit finite model-only publication for a sealed typed Map8 artifact.
/// Recheck the same typed proof and route, caller/runtime correspondence,
/// complete/short/missing-response histories and independent image readback
/// before staging and immediately before atomic no-clobber publication.
/// The own 0755-with-umask policy is not legacy profile mode parity.
/// Neither a legacy Map nor Set route can publish through this wrapper.
#[cfg(feature = "own-o0-typed-heap-map-model")]
pub fn publish_experimental_own_typed_heap_map_linked(
    artifact: &crate::OwnO0TypedHeapMapLinkedArtifact<'_>,
    proof: &rable_logic::heap_map_proof::VerifiedTypedHeapMap,
    route: super::experimental_heap::OwnO0HeapObjectRoute,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || {
        artifact.check_binding(proof, route)
    })
}

/// Explicit finite Text conversion/move/UTF8 model-only publication for its
/// original sealed proof, not Append or full legacy text-profile parity.
/// Replay every source/decoded history and exact runtime/caller/readback
/// before staging and immediately pre-link. The existing own O0 mode
/// 0755-with-umask policy is used, not native readiness or fallback.
#[cfg(feature = "own-o0-typed-text-model")]
pub fn publish_experimental_own_typed_text_linked(
    artifact: &super::typed_text_model::OwnO0TypedTextLinkedArtifact<'_>,
    proof: &rable_logic::PreparedComposedTextMachineLayout<'_>,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || artifact.check_binding(proof))
}

/// Explicit finite model-only publication for a sealed typed Set8 artifact.
/// Recheck the distinct Set proof and route, measured Set runtime/mode marker,
/// complete/short/missing-response histories (including read-only duplicates)
/// and independent image readback before staging and immediately pre-link.
/// The own 0755-with-umask policy is not legacy profile mode parity.
/// No Map proof, native readiness or fallback is admitted by this wrapper.
#[cfg(feature = "own-o0-typed-heap-set-model")]
pub fn publish_experimental_own_typed_heap_set_linked(
    artifact: &crate::OwnO0TypedHeapSetLinkedArtifact<'_>,
    proof: &rable_logic::heap_map_proof::VerifiedHeapSet,
    route: super::experimental_heap::OwnO0HeapObjectRoute,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || {
        artifact.check_binding(proof, route)
    })
}

/// Explicit original heap-set profile publication with the original 0500
/// file mode, never the ordinary own route's umask-dependent executable mode.
/// The exact distinct Set proof and immutable image are replayed at both
/// private publication boundaries; no legacy-token forgery or Map conversion.
#[cfg(feature = "own-o0-typed-heap-set-model")]
pub fn publish_own_heap_set_profile_linked(
    artifact: &crate::OwnO0TypedHeapSetLinkedArtifact<'_>,
    proof: &rable_logic::heap_map_proof::VerifiedHeapSet,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    use super::experimental_heap::OwnO0HeapObjectRoute;
    publish_checked_profile(artifact.bytes(), output, || {
        artifact.check_binding(proof, OwnO0HeapObjectRoute::TypedSet)
    })
}

// Keep this staging operation private to the typed publication wrappers in
// this module. Only immutable bytes from an existing proof-bound artifact
// and that same artifact's exact binding check may enter it. There is no
// public arbitrary-bytes writer and no proof-free publication path. The
// second binding is intentionally immediately before the atomic link.
fn publish_checked(
    bytes: &[u8],
    output: &Path,
    check_binding: impl Fn() -> Result<(), OwnO0Error>,
) -> Result<(), OwnO0PublishError> {
    use OwnO0PublishError::{BindingRejected, OutputRejected};
    check_binding().map_err(BindingRejected)?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    // Match the ordinary CLI's same-parent staging and atomic hard-link
    // policy, including dangling symlinks. No destination is opened for
    // writing and a failed link leaves an existing path untouched.
    let temporary = tempfile::Builder::new()
        .prefix(".rable-own-o0-")
        .tempdir_in(parent)
        .map_err(|why| OutputRejected(format!("{}: {why}", parent.display())))?;
    let path = temporary.path().join("program");
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .mode(0o755)
        .open(&path)
        .map_err(|why| OutputRejected(format!("creating staged ELF: {why}")))?;
    file.write_all(bytes)
        .and_then(|_| file.flush())
        .and_then(|_| file.seek(SeekFrom::Start(0)))
        .map_err(|why| OutputRejected(format!("staging ELF: {why}")))?;
    let mut readback = vec![0; bytes.len()];
    let mut trailing = [0];
    file.read_exact(&mut readback)
        .map_err(|why| OutputRejected(format!("reading staged ELF: {why}")))?;
    let extra = file
        .read(&mut trailing)
        .map_err(|why| OutputRejected(format!("checking staged ELF extent: {why}")))?;
    if readback.as_slice() != bytes || extra != 0 {
        return Err(OutputRejected(
            "staged ELF differs from exact modeled bytes".into(),
        ));
    }
    let held = file
        .metadata()
        .map_err(|why| OutputRejected(format!("checking staged ELF: {why}")))?;
    let named = fs::symlink_metadata(&path)
        .map_err(|why| OutputRejected(format!("checking staged ELF path: {why}")))?;
    let mode = held.mode();
    if !held.is_file()
        || !named.is_file()
        || held.dev() != named.dev()
        || held.ino() != named.ino()
        || held.nlink() != 1
        || named.nlink() != 1
        || held.len() != bytes.len() as u64
        || named.len() != held.len()
        || named.mode() != mode
        || mode & 0o500 != 0o500
        || mode & 0o7022 != 0
    {
        return Err(OutputRejected(
            "staged ELF extent, identity or executable mode differs".into(),
        ));
    }
    check_binding().map_err(BindingRejected)?;
    // No fallible operation follows successful publication. Dropping the
    // private temporary directory only removes its own name for the inode.
    fs::hard_link(&path, output)
        .map_err(|why| OutputRejected(format!("cannot publish {}: {why}", output.display())))?;
    Ok(())
}
