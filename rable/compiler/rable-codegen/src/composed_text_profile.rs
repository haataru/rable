//! One original text-profile source admission and classifier for both
//! explicitly selected producers. No producer selection or translation here.
use crate::composed_text_model::compare::check_scope;
use rable_logic::{
    PreparedComposedTextGraph, VerifiedSequenceModule, prepare_composed_byte_graph,
    prepare_composed_text_graph, prepare_native_sequence_layout,
};
use std::{fs, path::Path};

/// Exact bounded finite model coverage, not a physical process or heap trace.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextArtifactReport {
    pub modeled_histories: usize,
    pub max_growth_responses: usize,
    pub short_complete: usize,
    pub short_exhausted: usize,
    pub modeled_normal_status: u8,
}

pub(crate) fn prepare_text_profile<'a>(
    verified: &'a VerifiedSequenceModule,
    output: &Path,
) -> Result<(PreparedComposedTextGraph<'a>, bool), String> {
    match fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    check_scope(verified.module())?;
    if prepare_composed_byte_graph(verified).is_ok()
        || prepare_native_sequence_layout(verified).is_ok()
    {
        return Err("text profile requires a distinct checked text graph".into());
    }
    let graph = prepare_composed_text_graph(verified).map_err(|e| format!("text graph: {e:?}"))?;
    // Classify every stored operation, even dormant blocks/functions. Once
    // an append is present, only its separate gate may admit the graph;
    // a failed append proof/capture/model never falls back to ordinary Text.
    let append = verified
        .module()
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.ops)
        .any(|op| matches!(op, rable_mir::owned_sequence::Op::TextAppend { .. }));
    Ok((graph, append))
}
