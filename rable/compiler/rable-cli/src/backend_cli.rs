//! Explicit ordinary own O0 selection. The legacy backend remains the
//! default; every unsupported own route or profile fails without retry.
use rable_logic::VerifiedProgram;
use std::{ffi::OsStr, path::Path};

#[derive(Clone, Copy, Debug)]
pub(super) enum Backend {
    Legacy,
    Own(OwnRoute),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum OwnRoute {
    ClosedScalar,
    ClosedWidth,
    ClosedScalarDirect,
    WideDirect,
    RankedScalarLoop,
    FixedCopy,
    DynamicCopy,
    NominalSumCopy,
    NominalBuild,
    NominalMixedBuild,
    FixedSharedArray,
    TypedMutation,
    ByteResource,
    TypedMap8,
    TypedText,
    TypedSet8,
    OriginalByteBuffer,
    OriginalFileBuffer,
}

impl OwnRoute {
    pub(super) fn parse(value: &OsStr) -> Result<Self, String> {
        match value.to_str() {
            Some("closed-scalar") => Ok(Self::ClosedScalar),
            Some("closed-width") => Ok(Self::ClosedWidth),
            Some("closed-scalar-direct") => Ok(Self::ClosedScalarDirect),
            Some("wide-direct") => Ok(Self::WideDirect),
            Some("ranked-scalar-loop") => Ok(Self::RankedScalarLoop),
            Some("fixed-copy") => Ok(Self::FixedCopy),
            Some("dynamic-copy") => Ok(Self::DynamicCopy),
            Some("nominal-sum-copy") => Ok(Self::NominalSumCopy),
            Some("nominal-build") => Ok(Self::NominalBuild),
            Some("nominal-mixed-build") => Ok(Self::NominalMixedBuild),
            Some("fixed-shared-array") => Ok(Self::FixedSharedArray),
            Some("typed-mutation") => Ok(Self::TypedMutation),
            Some("byte-resource") => Ok(Self::ByteResource),
            Some("typed-map8") => Ok(Self::TypedMap8),
            Some("typed-text") => Ok(Self::TypedText),
            Some("typed-set8") => Ok(Self::TypedSet8),
            Some("original-byte-buffer") => Ok(Self::OriginalByteBuffer),
            Some("original-file-buffer") => Ok(Self::OriginalFileBuffer),
            _ => Err(
                "unknown --o0-route; select an explicitly supported ordinary own O0 route".into(),
            ),
        }
    }

    pub(super) fn name(self) -> &'static str {
        match self {
            Self::ClosedScalar => "closed-scalar",
            Self::ClosedWidth => "closed-width",
            Self::ClosedScalarDirect => "closed-scalar-direct",
            Self::WideDirect => "wide-direct",
            Self::RankedScalarLoop => "ranked-scalar-loop",
            Self::FixedCopy => "fixed-copy",
            Self::DynamicCopy => "dynamic-copy",
            Self::NominalSumCopy => "nominal-sum-copy",
            Self::NominalBuild => "nominal-build",
            Self::NominalMixedBuild => "nominal-mixed-build",
            Self::FixedSharedArray => "fixed-shared-array",
            Self::TypedMutation => "typed-mutation",
            Self::ByteResource => "byte-resource",
            Self::TypedMap8 => "typed-map8",
            Self::TypedText => "typed-text",
            Self::TypedSet8 => "typed-set8",
            Self::OriginalByteBuffer => "original-byte-buffer",
            Self::OriginalFileBuffer => "original-file-buffer",
        }
    }

    #[cfg(all(
        feature = "own-o0-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    fn codegen(self) -> Result<rable_codegen::OwnO0Route, String> {
        use rable_codegen::OwnO0Route as Route;
        Ok(match self {
            Self::ClosedScalar => Route::ClosedScalar,
            Self::ClosedWidth => Route::ClosedWidth,
            Self::ClosedScalarDirect => Route::ClosedScalarDirect,
            Self::WideDirect => Route::WideDirect,
            Self::RankedScalarLoop => Route::RankedScalarLoop,
            Self::FixedCopy => Route::FixedCopy,
            Self::DynamicCopy => Route::DynamicCopy,
            Self::NominalSumCopy => Route::NominalSumCopy,
            Self::NominalBuild => return Err("own O0 nominal-build requires its original source-bound Build authority; no backend fallback".into()),
            Self::NominalMixedBuild => return Err("own O0 nominal-mixed-build requires its original mixed source-bound Build authority; no backend fallback".into()),
            Self::FixedSharedArray => Route::FixedSharedArray,
            Self::TypedMutation => return Err(
                "own O0 typed-mutation requires its original sequence proof; no backend fallback"
                    .into(),
            ),
            Self::ByteResource => return Err(
                "own O0 byte-resource requires its original bounded resource proof; no backend fallback"
                    .into(),
            ),
            Self::TypedMap8 => return Err(
                "own O0 typed-map8 requires its original classified typed map proof; no backend fallback"
                    .into(),
            ),
            Self::TypedText => return Err(
                "own O0 typed-text requires its original Text-only sequence proof; no backend fallback"
                    .into(),
            ),
            Self::TypedSet8 => return Err(
                "own O0 typed-set8 requires its original distinct Set proof; no backend fallback"
                    .into(),
            ),
            Self::OriginalFileBuffer => return Err(
                "own O0 original-file-buffer requires its original closed File proof; no backend fallback".into(),
            ),
            Self::OriginalByteBuffer => return Err(
                "own O0 original-byte-buffer requires its original closed effect proof; no backend fallback".into(),
            ),
        })
    }
}

/// Native capability boundary only, not a parser or proof-admission check.
/// The Legacy marker is also the default of non-native commands; those
/// commands never require this capability.
pub(super) fn legacy_native_unavailable(command: &str) -> String {
    format!("legacy native {command} unavailable: enable the legacy-cranelift CLI feature")
}

pub(super) fn require_legacy_native(command: &str) -> Result<(), String> {
    if cfg!(feature = "legacy-cranelift") {
        Ok(())
    } else {
        Err(legacy_native_unavailable(command))
    }
}

impl Backend {
    pub(super) fn check_available(self) -> Result<(), String> {
        if matches!(self, Self::Own(OwnRoute::NominalMixedBuild))
            && !cfg!(all(
                feature = "own-o0-nominal-mixed-build-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route nominal-mixed-build unavailable: use a Linux x86-64 CLI with the own-o0-nominal-mixed-build-experimental feature".into());
        }
        if matches!(self, Self::Own(OwnRoute::NominalBuild))
            && !cfg!(all(
                feature = "own-o0-nominal-build-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route nominal-build unavailable: use a Linux x86-64 CLI with the own-o0-nominal-build-experimental feature".into());
        }
        if matches!(self, Self::Own(OwnRoute::TypedMutation))
            && !cfg!(all(
                feature = "own-o0-typed-mutation-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route typed-mutation unavailable: use a Linux x86-64 CLI with the own-o0-typed-mutation-experimental feature".into());
        }
        if matches!(self, Self::Own(OwnRoute::ByteResource))
            && !cfg!(all(
                feature = "own-o0-resource-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route byte-resource unavailable: use a Linux x86-64 CLI with the own-o0-resource-experimental feature".into());
        }
        if matches!(self, Self::Own(OwnRoute::TypedMap8))
            && !cfg!(all(
                feature = "own-o0-typed-map-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route typed-map8 unavailable: use a Linux x86-64 CLI with the own-o0-typed-map-experimental feature".into());
        }
        if matches!(self, Self::Own(OwnRoute::TypedText))
            && !cfg!(all(
                feature = "own-o0-typed-text-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route typed-text unavailable: use a Linux x86-64 CLI with the own-o0-typed-text-experimental feature".into());
        }
        if matches!(self, Self::Own(OwnRoute::TypedSet8))
            && !cfg!(all(
                feature = "own-o0-typed-set-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route typed-set8 unavailable: use a Linux x86-64 CLI with the own-o0-typed-set-experimental feature".into());
        }
        if matches!(self, Self::Own(OwnRoute::OriginalByteBuffer))
            && !cfg!(all(
                feature = "own-o0-original-byte-build-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route original-byte-buffer unavailable: use a Linux x86-64 CLI with the own-o0-original-byte-build-experimental feature".into());
        }
        if matches!(self, Self::Own(OwnRoute::OriginalFileBuffer))
            && !cfg!(all(
                feature = "own-o0-original-file-build-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err("own O0 route original-file-buffer unavailable: use a Linux x86-64 CLI with the own-o0-original-file-build-experimental feature".into());
        }
        if let Self::Own(route) = self
            && !cfg!(all(
                feature = "own-o0-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))
        {
            return Err(format!(
                "own O0 route {} unavailable: use a Linux x86-64 CLI with the own-o0-experimental feature",
                route.name()
            ));
        }
        Ok(())
    }

    /// The original implicit dispatcher owns the source once it claims it.
    /// This is checked *after* original admission, never by returning None
    /// and allowing a different producer or proof to retry the source.
    pub(super) fn require_legacy_profile(self, profile: &str) -> Result<(), String> {
        match self {
            Self::Legacy => require_legacy_native(profile),
            Self::Own(route) => Err(format!(
                "own O0 ordinary route {} does not admit the {profile} profile; no backend fallback",
                route.name()
            )),
        }
    }
}

#[cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn build(p: &VerifiedProgram, route: OwnRoute, output: &Path) -> Result<(), String> {
    super::check_entry(p)?;
    let selected = route.codegen()?;
    let artifact = rable_codegen::compile_experimental_own_o0(p, selected)
        .map_err(|why| format!("codegen: {why}"))?;
    rable_codegen::publish_experimental_own_o0(&artifact, p, selected, output)
        .map_err(|why| format!("codegen: {why}"))?;
    println!(
        "built {} with explicit own O0 route {} (independent model, full return {:#018x}; no generated process)",
        output.display(),
        route.name(),
        artifact.full_return_word()
    );
    Ok(())
}

#[cfg(not(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
pub(super) fn build(_p: &VerifiedProgram, route: OwnRoute, _output: &Path) -> Result<(), String> {
    Backend::Own(route).check_available()?;
    Err("own O0 unavailable".into())
}

#[cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const HELP: &str = "
Experimental ordinary build: rable build FILE.rb --backend own-o0 --o0-route ROUTE [-o OUTPUT]
Routes: closed-scalar, closed-width, closed-scalar-direct, wide-direct, ranked-scalar-loop, fixed-copy, dynamic-copy, nominal-sum-copy, fixed-shared-array. Explicit selection only; no profiles, retry, fallback, run or validate.
";

#[cfg(not(feature = "legacy-cranelift"))]
pub(super) const LEGACY_DISABLED_HELP: &str = "
This CLI was built without legacy-cranelift. Legacy native build/run/validate,
object and native proof-artifact publication routes are disabled; verification
and interpretation remain available. No automatic backend replacement.
";

#[cfg(all(
    feature = "own-o0-typed-mutation-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const TYPED_MUTATION_HELP: &str = "
With own-o0-typed-mutation-experimental: typed-mutation (bounded composed mixed typed Vec Pop/Replace, model-only, no execution or fallback).
";

#[cfg(all(
    feature = "own-o0-resource-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const BYTE_RESOURCE_HELP: &str = "
With own-o0-resource-experimental: byte-resource (bounded closed Vec<u8> resource graph, finite model-only publication; own output mode 0755 subject to umask, not legacy mode parity; no native readiness, execution or fallback).
Original resource profile: rable build FILE.rb --backend own-o0 --profile resource -o OUTPUT (same bounded resource proof and model-only report, exact mode 0500; no --o0-route, no fallback).
";

#[cfg(all(
    feature = "own-o0-typed-map-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const TYPED_MAP8_HELP: &str = "
With own-o0-typed-map-experimental: typed-map8 (source-classified typed bool/u8/i16/u64 Copy keys/values, capacities 0/2/4/8 and bounded status/byte return; finite model-only publication, own output mode 0755 subject to umask, not legacy mode parity; no native readiness, execution or fallback).
";

#[cfg(all(
    feature = "own-o0-heap-map-profile-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const HEAP_MAP_PROFILE_HELP: &str = "
Original heap-map profile: rable build FILE.rb --backend own-o0 --profile heap-map -o OUTPUT (same classified typed Map8 or bounded legacy 8/16/64/256/sparse4096, exact model-only report and mode 0500; no --o0-route, no fallback).
";

#[cfg(all(
    feature = "own-o0-typed-text-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const TYPED_TEXT_HELP: &str = "
With own-o0-typed-text-experimental: typed-text (bounded String conversion/move/UTF8, not Append or full legacy text parity; finite model-only publication, own output mode 0755 subject to umask; no native readiness, execution or fallback).
";

#[cfg(all(
    feature = "own-o0-text-profile-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const TEXT_PROFILE_HELP: &str = "
Original text profile: rable build FILE.rb --backend own-o0 --profile text -o OUTPUT (bounded conversion or Append, exact model-only report and mode 0500; no --o0-route, no fallback).
";

#[cfg(all(
    feature = "own-o0-typed-set-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const TYPED_SET8_HELP: &str = "
With own-o0-typed-set-experimental: typed-set8 (original distinct Set proof, bool/u8/i16/u64 Copy keys, capacities 0/2/4/8 and bounded status/byte return; duplicate insertion is read-only; finite model-only publication, own output mode 0755 subject to umask, not legacy mode parity; no native readiness, execution or fallback).
Original heap-set profile: rable build FILE.rb --backend own-o0 --profile heap-set -o OUTPUT (same distinct Set proof and model-only report, exact mode 0500; no --o0-route, no fallback).
";

#[cfg(all(
    feature = "own-o0-scoped-profile-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const SCOPED_PROFILE_HELP: &str = "
Original scoped-loan profile: rable build FILE.rb --backend own-o0 --profile scoped-loan -o OUTPUT (same homogeneous direct one/two-loan Unit-helper proof, exact model-only report and mode 0500; no --o0-route, no generated execution or fallback).
";

#[cfg(all(
    feature = "own-o0-original-byte-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const ORIGINAL_BYTE_BUILD_HELP: &str = "
With own-o0-original-byte-build-experimental: original-byte-buffer (original closed allocation/stdio proof; finite model-only Build, allocation extent 64 bytes, up to 4 allocation choices, 256 source steps and 1024 histories; -o OUTPUT or default leaf in an existing canonical caller-owned private 0700 directory, exact mode 0500; no full legacy parity, native readiness, generated execution or fallback).
";

// Called only after the original implicit profile dispatchers and ordinary
// project loader/verification have selected and admitted the source. Never
// retry a failed source seal via the generic own producer or legacy backend.
#[cfg(all(
    feature = "own-o0-nominal-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn build_nominal(
    p: &VerifiedProgram,
    input: &Path,
    output: &Path,
) -> Result<(), String> {
    use rable_codegen::prepare_experimental_own_o0_nominal_build;
    super::check_entry(p)?;
    let (directory, source_leaf, output_leaf) = nominal_directory(input, output, "nominal-build")?;
    let artifact = prepare_experimental_own_o0_nominal_build(p, &directory, source_leaf)
        .map_err(|e| format!("codegen: {e}"))?;
    let report = artifact.report();
    let [full] = report.matched.result.words.as_slice() else {
        return Err("nominal-build sealed scalar result differs".into());
    };
    artifact
        .publish_build(p, output_leaf)
        .map_err(|e| format!("codegen: {e}"))?;
    println!(
        "built {} with explicit own O0 route nominal-build ({:?}, independent model, full return {full:#018x}; mode 0500; no generated process)",
        output.display(),
        report.route
    );
    Ok(())
}
#[cfg(not(all(
    feature = "own-o0-nominal-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
pub(super) fn build_nominal(
    _p: &VerifiedProgram,
    _input: &Path,
    _output: &Path,
) -> Result<(), String> {
    Backend::Own(OwnRoute::NominalBuild).check_available()?;
    Err("own O0 nominal-build unavailable".into())
}
#[cfg(all(
    feature = "own-o0-nominal-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const NOMINAL_BUILD_HELP: &str = "
Restricted nominal Build: rable build FILE.rb --backend own-o0 --o0-route nominal-build -o OUTPUT
Single source and output leaves in one existing canonical private 0700 directory; six verified nominal pure/Copy-local register/stack routes, integer/Bool entry only, mode 0500. Build only; no generated process, fallback, run or validate.
";

#[cfg(all(
    any(
        feature = "own-o0-nominal-build-experimental",
        feature = "own-o0-nominal-mixed-build-experimental"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
fn nominal_directory<'a>(
    input: &'a Path,
    output: &'a Path,
    route: &'static str,
) -> Result<(rable_codegen::OwnO0NominalOutputDirectory, &'a str, &'a str), String> {
    use std::{fs, os::unix::ffi::OsStrExt};
    fn name<'a>(path: &'a Path, route: &'static str) -> Result<&'a str, String> {
        if path.as_os_str().as_bytes().ends_with(b"/") {
            return Err(format!(
                "{route} requires a file leaf, not a trailing slash"
            ));
        }
        path.file_name()
            .and_then(OsStr::to_str)
            .ok_or_else(|| format!("{route} requires a UTF-8 file leaf"))
    }
    fn parent(path: &Path, route: &'static str) -> Result<std::path::PathBuf, String> {
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::canonicalize(parent).map_err(|e| format!("{route} existing directory: {e}"))
    }
    let source_leaf = name(input, route)?;
    let output_leaf = name(output, route)?;
    if source_leaf == output_leaf {
        return Err(format!("{route} source and output must be distinct leaves"));
    }
    let root = parent(input, route)?;
    if parent(output, route)? != root {
        return Err(format!(
            "{route} requires source and output leaves in the same canonical private directory"
        ));
    }
    let directory = rable_codegen::OwnO0NominalOutputDirectory::open_private(&root)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok((directory, source_leaf, output_leaf))
}

#[cfg(all(
    feature = "own-o0-nominal-mixed-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn build_nominal_mixed(
    p: &VerifiedProgram,
    input: &Path,
    output: &Path,
) -> Result<(), String> {
    super::check_entry(p)?;
    let (directory, source_leaf, output_leaf) =
        nominal_directory(input, output, "nominal-mixed-build")?;
    let artifact =
        rable_codegen::prepare_experimental_own_o0_mixed_build(p, &directory, source_leaf)
            .map_err(|why| format!("codegen: {why}"))?;
    let report = artifact.report();
    let [full] = report.matched.matched.result.words.as_slice() else {
        return Err("nominal-mixed-build sealed scalar result differs".into());
    };
    artifact
        .publish_build(p, output_leaf)
        .map_err(|why| format!("codegen: {why}"))?;
    println!(
        "built {} with explicit own O0 route nominal-mixed-build ({:?}, independent model, full return {full:#018x}; mode 0500; no generated process)",
        output.display(),
        report.matched.route
    );
    Ok(())
}
#[cfg(not(all(
    feature = "own-o0-nominal-mixed-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
pub(super) fn build_nominal_mixed(
    _p: &VerifiedProgram,
    _input: &Path,
    _output: &Path,
) -> Result<(), String> {
    Backend::Own(OwnRoute::NominalMixedBuild).check_available()?;
    Err("own O0 nominal-mixed-build unavailable".into())
}
#[cfg(all(
    feature = "own-o0-nominal-mixed-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const NOMINAL_MIXED_BUILD_HELP: &str = "
Restricted mixed nominal Build: rable build FILE.rb --backend own-o0 --o0-route nominal-mixed-build -o OUTPUT
Single source and output leaves in one existing canonical private 0700 directory; admitted mixed nominal/Copy register/stack routes, integer/Bool entry only, mode 0500. Build only; no generated process, fallback, run or validate.
";

#[cfg(all(
    feature = "own-o0-original-file-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const ORIGINAL_FILE_BUILD_HELP: &str = "
With own-o0-original-file-build-experimental: original-file-buffer (original closed single-read File proof; raw/path-valid/standalone UTF-8 only; finite model-only Build, linked allocation extent at most 64 bytes, up to 4 allocation choices, 256 source steps and 1024 histories, one abstract basename; 1 MiB is an abstract threshold allowance only, not a larger linked extent; -o OUTPUT or default leaf in an existing canonical caller-owned private 0700 directory, exact mode 0500; no full legacy parity, native readiness, generated execution or fallback).
";

#[cfg(all(
    feature = "own-o0-typed-sequence-profile-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) const TYPED_SEQUENCE_PROFILE_HELP: &str = "
Original typed-sequence profile: rable build FILE.rb --backend own-o0 --profile typed-sequence -o OUTPUT (only original one-frame mixed Pop/Replace, model-only mode 0500 in an existing owned private 0700 directory; no --o0-route, generated process, native readiness or fallback).
";
