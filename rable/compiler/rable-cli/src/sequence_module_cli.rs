//! Opt-in finite proof for closed sequence modules. This
//! validates reachable calls from main, not arbitrary helper inputs.
//! Verification remains proof-only; the explicit typed-sequence build
//! separately checks a strict native subset of the same proof token.
use super::{project, report_json};
use rable_logic::{
    OwnedSequenceProofError, SequenceModuleArgument, SequenceModuleEvent, SequenceModuleProofError,
    SequenceModuleResult, SequenceModuleSite, SequenceOwnerSnapshot, VerifiedSequenceModule,
    verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    FunctionResult, LocalKind, OwnerFlavor, SequenceModule, ShapeId, Value,
};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

#[derive(Debug)]
struct ProofFailure {
    error: SequenceModuleProofError,
    function: Option<String>,
    modeled_owner_return: Option<String>,
    profile: &'static str,
    declaration: Option<project::SequenceSourceDeclaration>,
    call_chain: Vec<String>,
    readable_refutation: Option<String>,
}

impl ProofFailure {
    fn new(
        error: SequenceModuleProofError,
        module: &SequenceModule,
        declarations: &[project::SequenceSourceDeclaration],
    ) -> Self {
        let function = match &error {
            SequenceModuleProofError::Structural(diagnostic) => diagnostic.function,
            SequenceModuleProofError::Transition { site, .. }
            | SequenceModuleProofError::UnexpectedReturn { site, .. }
            | SequenceModuleProofError::UnexpectedOwnerReturn { site, .. }
            | SequenceModuleProofError::InvalidState(site) => Some(site.function),
            _ => None,
        }
        .and_then(|id| module.functions.get(id))
        .map(|function| function.name.clone());
        let modeled_owner_return = owner_return_snapshot(&error, module);
        let declaration = function
            .as_deref()
            .and_then(|name| declarations.iter().find(|d| d.name == name))
            .cloned();
        let call_chain = named_call_chain(&error, module);
        let readable_refutation =
            readable_return_failure(&error, module, declaration.as_ref(), &call_chain);
        Self {
            error,
            function,
            modeled_owner_return,
            profile: module_profile(module),
            declaration,
            call_chain,
            readable_refutation,
        }
    }

    fn site(&self) -> Option<SequenceModuleSite> {
        match &self.error {
            SequenceModuleProofError::Transition { site, .. }
            | SequenceModuleProofError::UnexpectedReturn { site, .. }
            | SequenceModuleProofError::UnexpectedOwnerReturn { site, .. }
            | SequenceModuleProofError::InvalidState(site) => Some(*site),
            _ => None,
        }
    }

    fn status(&self) -> &'static str {
        match self.error {
            SequenceModuleProofError::UnexpectedReturn { .. }
            | SequenceModuleProofError::UnexpectedOwnerReturn { .. }
            | SequenceModuleProofError::Transition {
                error: OwnedSequenceProofError::OutOfBounds { .. },
                ..
            } => "refuted",
            SequenceModuleProofError::ResourceLimit
            | SequenceModuleProofError::Transition {
                error:
                    OwnedSequenceProofError::ResourceLimit
                    | OwnedSequenceProofError::OutsideProfile { .. },
                ..
            } => "unknown",
            _ => "error",
        }
    }

    fn describe(&self) -> String {
        self.readable_refutation
            .clone()
            .unwrap_or_else(|| self.detail())
    }

    fn detail(&self) -> String {
        match &self.function {
            Some(name) => format!("sequence module proof in {name}: {:?}", self.error),
            None => format!("sequence module proof: {:?}", self.error),
        }
    }
}

#[derive(Debug)]
enum Failure {
    Source(report_json::FrontEndFailure),
    Proof(Box<ProofFailure>),
}

type Verification = Result<VerifiedSequenceModule, Failure>;

const DESCRIPTION: &str = "Every modeled ordinary path from closed main meets the actual reachable helper and main return relations, with initialized typed ownership and cleanup. Uncalled declarations have static checks only. Helper contracts are not proved for arbitrary inputs. This verification command does not admit or emit an executable.";

const COPY_PROFILE: &str = "closed-copy-call-sequence-proof-only";
const OWNER_PROFILE: &str = "closed-owner-transfer-sequence-proof-only";
const LOAN_PROFILE: &str = "closed-whole-owner-loan-sequence-proof-only";
const TEXT_PROFILE: &str = "closed-utf8-owner-sequence-proof-only";

fn module_profile(module: &SequenceModule) -> &'static str {
    if module.functions.iter().any(|function| {
        matches!(function.result, FunctionResult::Owner(owner) if owner.flavor == OwnerFlavor::Utf8Text)
            || function.locals.iter().any(|local| local.kind.owner_type().is_some_and(|owner| owner.flavor == OwnerFlavor::Utf8Text))
    }) {
        TEXT_PROFILE
    } else if module.functions.iter().any(|function| {
        function
            .locals
            .iter()
            .any(|local| local.kind.loan().is_some())
    }) {
        LOAN_PROFILE
    } else if owner_profile(module) {
        OWNER_PROFILE
    } else {
        COPY_PROFILE
    }
}

fn owner_profile(module: &SequenceModule) -> bool {
    module.functions.iter().any(|function| {
        matches!(function.result, FunctionResult::Owner(_))
            || function.params.iter().any(|id| {
                function.locals.get(*id).is_some_and(|local| {
                    matches!(local.kind, LocalKind::Owner(_)) || local.kind.loan().is_some()
                })
            })
    })
}

fn checked(path: &Path) -> Verification {
    let loaded = project::load_sequence_module(path).map_err(Failure::Source)?;
    verify_sequence_module(&loaded.module).map_err(|error| {
        Failure::Proof(Box::new(ProofFailure::new(
            error,
            &loaded.module,
            &loaded.declarations,
        )))
    })
}

fn named_call_chain(error: &SequenceModuleProofError, module: &SequenceModule) -> Vec<String> {
    let (site, callers) = match error {
        SequenceModuleProofError::UnexpectedReturn { site, callers, .. }
        | SequenceModuleProofError::UnexpectedOwnerReturn { site, callers, .. } => (site, callers),
        _ => return vec![],
    };
    callers
        .iter()
        .chain(std::iter::once(site))
        .map(|site| {
            module
                .functions
                .get(site.function)
                .map(|function| function.name.clone())
                .unwrap_or_else(|| format!("function #{}", site.function))
        })
        .collect()
}

// The source declaration keeps the original nominal spelling in its
// contract. Format records using their actual declared field names, not
// fabricated names derived from the specialization's internal identifier.
fn display_value(ty: Option<&Ty>, value: &Value) -> String {
    match (ty, value) {
        (Some(Ty::Record { fields, .. }), Value::Record { fields: values, .. })
            if fields.len() == values.len() =>
        {
            let names = fields
                .iter()
                .zip(values)
                .map(|((name, ty), value)| format!("{name}: {}", display_value(Some(ty), value)))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{{{names}}}")
        }
        (Some(Ty::Array(element, n)), Value::Array(values)) if *n == values.len() => {
            let values = values
                .iter()
                .map(|value| display_value(Some(element), value))
                .collect::<Vec<_>>()
                .join(", ");
            format!("[{values}]")
        }
        (_, Value::I8(v)) => v.to_string(),
        (_, Value::I16(v)) => v.to_string(),
        (_, Value::I32(v)) => v.to_string(),
        (_, Value::I64(v)) => v.to_string(),
        (_, Value::U8(v)) => v.to_string(),
        (_, Value::U16(v)) => v.to_string(),
        (_, Value::U32(v)) => v.to_string(),
        (_, Value::U64(v)) => v.to_string(),
        (_, Value::Bool(v)) => v.to_string(),
        _ => format!("{value:?}"),
    }
}

fn display_owner(module: &SequenceModule, owner: &SequenceOwnerSnapshot) -> String {
    let ty = module.shapes.get(owner.shape);
    let prefix = owner
        .prefix
        .iter()
        .map(|value| display_value(ty, value))
        .collect::<Vec<_>>()
        .join(", ");
    let kind = match owner.flavor {
        OwnerFlavor::Vector => "owner",
        OwnerFlavor::Utf8Text => "UTF-8 text owner",
    };
    format!(
        "logical {kind} #{} (capacity {}, length {}, initialized prefix [{}])",
        owner.identity,
        owner.capacity,
        owner.prefix.len(),
        prefix
    )
}

fn readable_return_failure(
    error: &SequenceModuleProofError,
    module: &SequenceModule,
    declaration: Option<&project::SequenceSourceDeclaration>,
    call_chain: &[String],
) -> Option<String> {
    let (site, arguments, result) = match error {
        SequenceModuleProofError::UnexpectedReturn {
            site,
            arguments,
            actual,
            ..
        } => {
            let function = module.functions.get(site.function)?;
            let arguments = function
                .params
                .iter()
                .zip(arguments)
                .map(|(id, value)| {
                    let ty = match function.locals.get(*id)?.kind {
                        LocalKind::Value(shape) => module.shapes.get(shape),
                        _ => None,
                    };
                    Some(display_value(ty, value))
                })
                .collect::<Option<Vec<_>>>()?;
            let ty = function
                .result
                .copy_result()
                .flatten()
                .and_then(|shape| module.shapes.get(shape));
            let result = actual
                .as_deref()
                .map(|value| display_value(ty, value))
                .unwrap_or_else(|| "()".into());
            (site, arguments, result)
        }
        SequenceModuleProofError::UnexpectedOwnerReturn {
            site,
            arguments,
            actual,
            ..
        } => {
            let arguments = arguments
                .iter()
                .map(|arg| match arg {
                    SequenceModuleArgument::Copy { shape, value } => {
                        display_value(module.shapes.get(*shape), value)
                    }
                    SequenceModuleArgument::Take(owner) => display_owner(module, owner),
                    SequenceModuleArgument::Share(owner) => {
                        format!("shared loan of {}", display_owner(module, owner))
                    }
                    SequenceModuleArgument::Mut(owner) => {
                        format!("exclusive loan of {}", display_owner(module, owner))
                    }
                })
                .collect();
            let result = match actual.as_ref() {
                SequenceModuleResult::Unit => "()".into(),
                SequenceModuleResult::Copy { shape, value } => {
                    display_value(module.shapes.get(*shape), value)
                }
                SequenceModuleResult::Owner(owner) => display_owner(module, owner),
            };
            (site, arguments, result)
        }
        _ => return None,
    };
    let function = module.functions.get(site.function)?;
    let mut out = format!(
        "return contract of {} is false for this modeled call",
        function.name
    );
    if let Some(declaration) = declaration {
        let loc = &declaration.location;
        let _ = write!(
            out,
            " (declaration {}:{}:{})",
            loc.file.display(),
            loc.line,
            loc.column
        );
        for clause in &declaration.ensures {
            // Preserve exact clause text in JSON; compact whitespace for
            // the human diagnostic while retaining the source location.
            let text = clause
                .expression
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            let _ = write!(
                out,
                "\n  ensures {{{text}}} (line {})",
                clause.location.line
            );
        }
    }
    if !call_chain.is_empty() {
        let _ = write!(
            out,
            "\n  call path: {} (activation {})",
            call_chain.join(" -> "),
            site.activation
        );
    }
    if !arguments.is_empty() {
        let arguments = arguments
            .iter()
            .enumerate()
            .map(|(index, value)| {
                let name = declaration
                    .and_then(|d| d.parameters.get(index))
                    .cloned()
                    .unwrap_or_else(|| format!("argument {}", index + 1));
                format!("{name} = {value}")
            })
            .collect::<Vec<_>>()
            .join("; ");
        let _ = write!(out, "\n  actual arguments: {arguments}");
    }
    let _ = write!(out, "\n  actual result: {result}");
    Some(out)
}

fn source_location_json(out: &mut String, loc: &project::SequenceSourceLocation) {
    out.push_str("{\"file\":");
    report_json::quoted(out, &loc.file.to_string_lossy());
    let _ = write!(
        out,
        ",\"line\":{},\"column\":{},\"start_byte\":{},\"end_byte\":{}}}",
        loc.line, loc.column, loc.start, loc.end
    );
}

fn string_array(out: &mut String, values: &[String]) {
    out.push('[');
    for (i, value) in values.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        report_json::quoted(out, value);
    }
    out.push(']');
}

fn declaration_json(out: &mut String, declaration: &project::SequenceSourceDeclaration) {
    out.push_str("{\"name\":");
    report_json::quoted(out, &declaration.name);
    out.push_str(",\"location\":");
    source_location_json(out, &declaration.location);
    out.push_str(",\"parameters\":");
    string_array(out, &declaration.parameters);
    out.push_str(",\"ensures\":[");
    for (i, clause) in declaration.ensures.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"location\":");
        source_location_json(out, &clause.location);
        out.push_str(",\"expression\":");
        report_json::quoted(out, &clause.expression);
        out.push('}');
    }
    out.push_str("]}");
}

/// Count actual reachable completed functions from the proof observation
/// relation. Static declaration admission alone is not a dynamic proof.
fn reached(proof: &VerifiedSequenceModule) -> BTreeSet<usize> {
    proof
        .observations()
        .iter()
        .flat_map(|row| &row.events)
        .filter_map(|event| match event {
            SequenceModuleEvent::Return { site, .. } => Some(site.function),
            _ => None,
        })
        .collect()
}

fn unreachable_names<'a>(
    proof: &'a VerifiedSequenceModule,
    reached: &BTreeSet<usize>,
) -> Vec<&'a str> {
    proof
        .module()
        .functions
        .iter()
        .enumerate()
        .filter(|(id, _)| !reached.contains(id))
        .map(|(_, function)| function.name.as_str())
        .collect()
}

fn location(out: &mut String, site: SequenceModuleSite) {
    let _ = write!(
        out,
        "{{\"function_id\":{},\"activation\":{},\"block\":{},\"op\":",
        site.function, site.activation, site.site.block
    );
    match site.site.op {
        Some(op) => {
            let _ = write!(out, "{op}");
        }
        None => out.push_str("null"),
    }
    out.push('}');
}

// Integers are decimal strings, so full-width u64/i64 remain exact even
// in JSON consumers that store numbers as binary64.
fn integer(out: &mut String, kind: &str, value: impl std::fmt::Display) {
    out.push_str("{\"kind\":");
    report_json::quoted(out, kind);
    out.push_str(",\"value\":");
    report_json::quoted(out, &value.to_string());
    out.push('}');
}

fn value_json(out: &mut String, value: &Value) {
    match value {
        Value::I8(v) => integer(out, "i8", v),
        Value::I16(v) => integer(out, "i16", v),
        Value::I32(v) => integer(out, "i32", v),
        Value::I64(v) => integer(out, "i64", v),
        Value::U8(v) => integer(out, "u8", v),
        Value::U16(v) => integer(out, "u16", v),
        Value::U32(v) => integer(out, "u32", v),
        Value::U64(v) => integer(out, "u64", v),
        Value::Bool(v) => {
            let _ = write!(out, "{{\"kind\":\"bool\",\"value\":{v}}}");
        }
        Value::Record { name, fields } => {
            out.push_str("{\"kind\":\"record\",\"name\":");
            report_json::quoted(out, name);
            out.push_str(",\"fields\":");
            values_json(out, fields);
            out.push('}');
        }
        Value::Array(values) => {
            out.push_str("{\"kind\":\"array\",\"elements\":");
            values_json(out, values);
            out.push('}');
        }
    }
}

fn values_json(out: &mut String, values: &[Value]) {
    out.push('[');
    for (i, value) in values.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        value_json(out, value);
    }
    out.push(']');
}

fn shape_json(out: &mut String, module: &SequenceModule, shape: ShapeId) {
    let _ = write!(out, "\"shape_id\":{shape},\"shape\":");
    match module.shapes.get(shape) {
        Some(ty) => report_json::quoted(out, &format!("{ty:?}")),
        None => out.push_str("null"),
    }
}

fn owner_json(out: &mut String, module: &SequenceModule, owner: &SequenceOwnerSnapshot) {
    let _ = write!(out, "{{\"identity\":{},", owner.identity);
    shape_json(out, module, owner.shape);
    // Existing vector-only JSON omits flavor for compatibility. Text can
    // never be inferred from its U8 storage shape alone.
    if owner.flavor == OwnerFlavor::Utf8Text {
        out.push_str(",\"flavor\":\"utf8-text\"");
    }
    let _ = write!(
        out,
        ",\"capacity\":{},\"initialized_length\":{},\"initialized_prefix\":",
        owner.capacity,
        owner.prefix.len()
    );
    values_json(out, &owner.prefix);
    out.push('}');
}

fn copy_json(out: &mut String, module: &SequenceModule, shape: ShapeId, value: &Value) {
    out.push_str("{\"mode\":\"copy\",");
    shape_json(out, module, shape);
    out.push_str(",\"value\":");
    value_json(out, value);
    out.push('}');
}

/// Structured old/actual snapshots from the concrete abstract proof
/// failure, not a purported native observation or replay schedule.
fn owner_return_snapshot(
    error: &SequenceModuleProofError,
    module: &SequenceModule,
) -> Option<String> {
    let SequenceModuleProofError::UnexpectedOwnerReturn {
        callers,
        arguments,
        actual,
        ..
    } = error
    else {
        return None;
    };
    let mut out = String::from("{\"callers\":[");
    for (i, caller) in callers.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        location(&mut out, *caller);
    }
    out.push_str("],\"arguments\":[");
    for (i, argument) in arguments.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        match argument {
            SequenceModuleArgument::Copy { shape, value } => {
                copy_json(&mut out, module, *shape, value)
            }
            SequenceModuleArgument::Take(snapshot)
            | SequenceModuleArgument::Share(snapshot)
            | SequenceModuleArgument::Mut(snapshot) => {
                let mode = match argument {
                    SequenceModuleArgument::Take(_) => "take",
                    SequenceModuleArgument::Share(_) => "share",
                    SequenceModuleArgument::Mut(_) => "mut",
                    _ => unreachable!("owner-shaped argument arm"),
                };
                out.push_str("{\"mode\":");
                report_json::quoted(&mut out, mode);
                out.push_str(",\"owner\":");
                owner_json(&mut out, module, snapshot);
                out.push('}');
            }
        }
    }
    out.push_str("],\"actual\":");
    match actual.as_ref() {
        SequenceModuleResult::Unit => out.push_str("{\"mode\":\"unit\"}"),
        SequenceModuleResult::Copy { shape, value } => copy_json(&mut out, module, *shape, value),
        SequenceModuleResult::Owner(snapshot) => {
            out.push_str("{\"mode\":\"owner\",\"owner\":");
            owner_json(&mut out, module, snapshot);
            out.push('}');
        }
    }
    out.push('}');
    Some(out)
}

/// Counts are trace events summed over complete modeled main paths,
/// not unique static sites or real allocations.
fn owner_event_counts(proof: &VerifiedSequenceModule) -> (usize, usize) {
    proof
        .observations()
        .iter()
        .flat_map(|row| &row.events)
        .fold((0, 0), |(calls, returns), event| match event {
            SequenceModuleEvent::OwnerCall { .. } => (calls + 1, returns),
            SequenceModuleEvent::Return {
                return_value: SequenceModuleResult::Owner(_),
                ..
            } => (calls, returns + 1),
            _ => (calls, returns),
        })
}

fn text_event_count(proof: &VerifiedSequenceModule) -> usize {
    proof
        .observations()
        .iter()
        .flat_map(|row| &row.events)
        .filter(|event| matches!(event, SequenceModuleEvent::TextConversion { .. }))
        .count()
}

fn json_report(path: &Path, result: &Verification) -> String {
    let verified = result.is_ok();
    let status = match result {
        Ok(_) => "verified",
        Err(Failure::Source(_)) => "error",
        Err(Failure::Proof(failure)) => failure.status(),
    };
    let profile = match result {
        Ok(proof) => module_profile(proof.module()),
        Err(Failure::Proof(failure)) => failure.profile,
        // Front-end failure produced no typed module. Keep the existing
        // command-family label for backwards compatible error reports.
        Err(Failure::Source(_)) => COPY_PROFILE,
    };
    let mut out = String::from("{\"schema_version\":1,\"profile\":");
    report_json::quoted(&mut out, profile);
    out.push_str(",\"proof_scope\":\"closed-main-reachable-calls\",\"file\":");
    report_json::quoted(&mut out, &path.to_string_lossy());
    out.push_str(",\"status\":");
    report_json::quoted(&mut out, status);
    let _ = write!(
        out,
        ",\"admitted\":false,\"proof_verified\":{verified},\"execution_supported\":false"
    );
    match result {
        Ok(proof) => {
            let reached = reached(proof);
            let unreachable = unreachable_names(proof, &reached);
            let (owner_calls, owner_returns) = owner_event_counts(proof);
            let _ = write!(
                out,
                ",\"normal_paths\":{},\"observed_return_count\":{},\"proof_work\":{},\"declaration_count\":{},\"reachable_function_count\":{},\"unreached_function_count\":{},\"modeled_owner_call_events\":{owner_calls},\"modeled_owner_return_events\":{owner_returns},\"peak_owners\":{},\"peak_cells\":{},\"peak_locals\":{},\"call_depth\":{},\"unreached_functions\":[",
                proof.normal_paths(),
                proof.observed_returns().len(),
                proof.proof_work(),
                proof.module().functions.len(),
                reached.len(),
                unreachable.len(),
                proof.bounds().peak_owners,
                proof.bounds().peak_cells,
                proof.bounds().peak_locals,
                proof.bounds().call_depth,
            );
            for (i, name) in unreachable.iter().enumerate() {
                if i > 0 { out.push(','); }
                report_json::quoted(&mut out, name);
            }
            out.push(']');
        }
        Err(_) => out.push_str(",\"normal_paths\":null,\"observed_return_count\":null,\"proof_work\":null,\"declaration_count\":null,\"reachable_function_count\":null,\"unreached_function_count\":null,\"modeled_owner_call_events\":null,\"modeled_owner_return_events\":null,\"peak_owners\":null,\"peak_cells\":null,\"peak_locals\":null,\"call_depth\":null,\"unreached_functions\":null"),
    }
    if profile == TEXT_PROFILE {
        out.push_str(",\"modeled_text_conversion_events\":");
        match result {
            Ok(proof) => {
                let _ = write!(out, "{}", text_event_count(proof));
            }
            Err(_) => out.push_str("null"),
        }
    }
    let source_failure = match result {
        Err(Failure::Source(error)) => Some(error),
        _ => None,
    };
    out.push_str(",\"diagnostics\":[");
    report_json::diagnostics(&mut out, source_failure);
    out.push_str("],\"findings\":[");
    if source_failure.is_none() {
        let failure = match result {
            Err(Failure::Proof(failure)) => Some(failure.as_ref()),
            _ => None,
        };
        out.push_str("{\"id\":1,\"function\":");
        report_json::quoted(
            &mut out,
            failure
                .and_then(|f| f.function.as_deref())
                .unwrap_or("sequence-module"),
        );
        out.push_str(",\"obligation\":");
        match failure {
            Some(failure) => report_json::quoted(&mut out, &failure.describe()),
            None => report_json::quoted(&mut out, DESCRIPTION),
        }
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, if verified { "proved" } else { status });
        out.push_str(",\"site\":");
        match failure.and_then(ProofFailure::site) {
            Some(site) => location(&mut out, site),
            None => out.push_str("null"),
        }
        out.push_str(",\"source_declaration\":");
        match failure.and_then(|f| f.declaration.as_ref()) {
            Some(declaration) => declaration_json(&mut out, declaration),
            None => out.push_str("null"),
        }
        out.push_str(",\"call_chain\":");
        string_array(
            &mut out,
            failure.map_or(&[] as &[String], |f| f.call_chain.as_slice()),
        );
        out.push_str(",\"proof_detail\":");
        match failure {
            Some(failure) => report_json::quoted(&mut out, &failure.detail()),
            None => out.push_str("null"),
        }
        out.push_str(",\"modeled_owner_return\":");
        out.push_str(
            failure
                .and_then(|failure| failure.modeled_owner_return.as_deref())
                .unwrap_or("null"),
        );
        // Diagnostic includes actual typed arguments/result and locations
        // where available, not an independently replayable full schedule.
        out.push_str(",\"counterexample\":[]}");
    }
    out.push_str("]}");
    out
}

pub(super) fn verify(path: &Path, json: bool) -> Result<u8, String> {
    let result = checked(path);
    if json {
        println!("{}", json_report(path, &result));
        return Ok(if result.is_ok() { 0 } else { 1 });
    }
    match result {
        Ok(proof) => {
            let reached = reached(&proof);
            let (owner_calls, owner_returns) = owner_event_counts(&proof);
            println!("{}: verified: {DESCRIPTION}", path.display());
            println!(
                "{} complete modeled normal paths, {} distinct main returns; {}/{} declarations reached; relative peak {} owners / {} logical cells. No executable emitted.",
                proof.normal_paths(),
                proof.observed_returns().len(),
                reached.len(),
                proof.module().functions.len(),
                proof.bounds().peak_owners,
                proof.bounds().peak_cells
            );
            if owner_profile(proof.module()) {
                println!(
                    "{owner_calls} modeled owner-bearing call events and {owner_returns} owner-valued return events across complete main paths."
                );
            }
            if module_profile(proof.module()) == TEXT_PROFILE {
                println!(
                    "{} modeled UTF-8 or into-bytes conversion events across complete main paths.",
                    text_event_count(&proof)
                );
            }
            let unreachable = unreachable_names(&proof, &reached);
            if !unreachable.is_empty() {
                println!("Static checks only: {}", unreachable.join(", "));
            }
            Ok(0)
        }
        Err(Failure::Source(error)) => Err(error.human(path)),
        Err(Failure::Proof(failure)) => Err(format!(
            "{}: {}: {}",
            path.display(),
            failure.status(),
            failure.describe()
        )),
    }
}

// Own-only builds still perform the original source checks and obtain the
// original proof, but these explicit legacy native routes have no alternate
// producer. A proof token is not permission to publish an executable.
#[cfg(all(
    not(feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
fn reject_legacy_native(
    command: &str,
    _proof: VerifiedSequenceModule,
    _output: &Path,
) -> Result<u8, String> {
    Err(super::backend_cli::legacy_native_unavailable(command))
}

/// Explicit build route only. Use the same parsed, lowered and proved module
/// as verification; no reload, proof bypass or fallback to another profile.
/// Backend eligibility and executable publication are separate checks.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn checked_typed_sequence_build(
    path: &Path,
    output: &Path,
) -> Result<VerifiedSequenceModule, String> {
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    checked(path).map_err(|why| match why {
        Failure::Source(error) => error.human(path),
        Failure::Proof(failure) => format!(
            "{}: {}: {}",
            path.display(),
            failure.status(),
            failure.describe()
        ),
    })
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    let proof = checked_typed_sequence_build(path, output)?;
    #[cfg(feature = "legacy-cranelift")]
    {
        build_legacy_typed_sequence(proof, output)
    }
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        reject_legacy_native("build --profile typed-sequence", proof, output)
    }
}

// Only the explicit original SingleMixed own Build profile. The original
// checked source is owned once; no implicit producer, ordinary native route,
// or fallback can consume a source rejected by this selected graph.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_own_typed_sequence_profile(path: &Path, output: &Path) -> Result<u8, String> {
    let proof = checked_typed_sequence_build(path, output)?;
    let rejected = |why: &str| {
        format!(
            "{}: own O0 typed-sequence rejected: {why}; no backend fallback",
            path.display()
        )
    };
    // As with the original library profile, canonical destination/leaf
    // validation follows the original source proof and precedes selection.
    let leaf = output
        .file_name()
        .and_then(std::ffi::OsStr::to_str)
        .ok_or_else(|| rejected("output requires a UTF-8 destination leaf"))?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = std::fs::canonicalize(parent)
        .map_err(|why| rejected(&format!("output directory: {why}")))?;
    let canonical = parent.join(leaf);
    match std::fs::symlink_metadata(&canonical) {
        Ok(_) => {
            return Err(rejected(&format!(
                "output already exists: {}",
                canonical.display()
            )));
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => {
            return Err(rejected(&format!(
                "cannot inspect output {}: {e}",
                canonical.display()
            )));
        }
    }
    #[cfg(feature = "own-o0-typed-sequence-profile-experimental")]
    {
        let root = rable_codegen::OwnO0SingleMixedBuildDirectory::open_private(&parent)
            .map_err(|why| rejected(&why.to_string()))?;
        let report =
            rable_codegen::build_experimental_own_single_mixed_model_elf(&proof, &root, leaf)
                .map_err(|why| rejected(&why.to_string()))?;
        println!(
            "built {}: typed-sequence profile, single-mixed, explicit own O0; {} full modeled allocation histories (maximum {} positive growth responses), {} shorter complete and {} shorter incomplete histories; modeled normal exit {}",
            output.display(),
            report.modeled_full_histories,
            report.max_growth_responses,
            report.modeled_short_complete,
            report.modeled_short_incomplete,
            report.modeled_normal_status
        );
        println!(
            "Exact finite source/byte/CPU/owner model-only publication, mode 0500. No generated process was executed during compilation. No physical heap trace or native readiness claim."
        );
        Ok(0)
    }
    #[cfg(not(feature = "own-o0-typed-sequence-profile-experimental"))]
    {
        // Pure original stored-site and source/graph layout classification,
        // not native codegen, even in a CLI without either backend feature.
        use rable_codegen::{
            OwnO0OriginalTypedSequenceRoute as Route,
            classify_experimental_own_original_typed_sequence as classify,
        };
        if classify(&proof).map_err(|why| rejected(&why))? != Route::SingleMixed {
            return Err(rejected(
                "original single Mixed model-only Build requires both stored operations in one frame",
            ));
        }
        let graph = rable_logic::prepare_byte_mixed_graph(&proof)
            .map_err(|why| rejected(&format!("typed Mixed byte graph: {why:?}")))?;
        let _plan = rable_logic::prepare_typed_mixed_machine_layout(&graph)
            .map_err(|why| rejected(&format!("typed Mixed machine preparation: {why:?}")))?;
        Err("own O0 typed-sequence profile unavailable: use a Linux x86-64 CLI with the own-o0-typed-sequence-profile-experimental feature; no backend fallback".into())
    }
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_own_typed_sequence_profile(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("own O0 typed-sequence profile requires Linux x86-64; no backend fallback".into())
}

#[cfg(all(
    feature = "legacy-cranelift",
    target_os = "linux",
    target_arch = "x86_64"
))]
fn build_legacy_typed_sequence(proof: VerifiedSequenceModule, output: &Path) -> Result<u8, String> {
    // Multi-function mutation is selected only from the authenticated stored
    // exits. No mutation retains the ordinary composed route; one-kind
    // composed mutation is rejected, and both kinds use model-only publication.
    if proof.module().functions.len() > 1 && rable_codegen::composed_mixed_mutation_profile(&proof)?
    {
        let report = rable_codegen::build_composed_mixed_mutation_elf(&proof, output)?;
        println!(
            "built {}: typed-sequence profile, composed-mixed; {} full modeled allocation histories (maximum {} positive growth responses), {} shorter complete and {} shorter incomplete histories; modeled normal exit {}",
            output.display(),
            report.modeled_full_histories,
            report.max_growth_responses,
            report.modeled_short_complete,
            report.modeled_short_incomplete,
            report.modeled_normal_status
        );
        println!(
            "No generated process was executed during compilation. Bounded composed Vector mutation model validation, not a physical heap trace."
        );
        return Ok(0);
    }
    // For exactly one frame classify every stored exit, not the reached path.
    // A selected graph rejection is final; never retry the ordinary profile.
    if proof.module().functions.len() == 1
        && rable_codegen::typed_mutation_profile(&proof)?
            == Some(rable_logic::TypedMutationProfile::Mixed)
    {
        let report = rable_codegen::build_mixed_mutation_elf(&proof, output)?;
        println!(
            "built {}: typed-sequence profile, mixed; {} full modeled allocation histories (maximum {} positive growth responses), {} shorter complete and {} shorter incomplete histories; modeled normal exit {}",
            output.display(),
            report.modeled_full_histories,
            report.max_growth_responses,
            report.modeled_short_complete,
            report.modeled_short_incomplete,
            report.modeled_normal_status,
        );
        println!(
            "No generated process was executed during compilation. Bounded one-frame Vector mutation model validation, not a physical heap trace."
        );
        return Ok(0);
    }
    if proof.module().functions.len() == 1
        && rable_codegen::typed_mutation_profile(&proof)?.is_some()
    {
        let report = rable_codegen::build_typed_mutation_elf(&proof, output)?;
        let profile = match report.profile {
            rable_logic::TypedMutationProfile::Pop => "pop-only",
            rable_logic::TypedMutationProfile::Replace => "replace-only",
            rable_logic::TypedMutationProfile::Mixed => {
                return Err("mixed mutation unexpectedly reached the legacy native build".into());
            }
        };
        println!(
            "built {}: typed-sequence profile, {profile}; {} full modeled allocation histories (maximum {} positive growth responses), {} shorter complete and {} shorter incomplete histories; controlled ordinary native exit {}",
            output.display(),
            report.modeled_full_histories,
            report.max_growth_responses,
            report.modeled_short_complete,
            report.modeled_short_incomplete,
            report.native_status,
        );
        println!(
            "Bounded one-frame Vector mutation validation only; shorter missing responses are not ordinary executions. The native run observes exit status and descriptors, not a physical heap trace."
        );
        return Ok(0);
    }
    let report = rable_codegen::build_typed_sequence_elf(&proof, output)?;
    println!(
        "built {}: typed-sequence profile; {} modeled allocation histories (maximum {} positive growth responses); controlled ordinary native exit {}",
        output.display(),
        report.modeled_histories,
        report.max_growth_responses,
        report.native_status,
    );
    println!(
        "Bounded standalone typed sequence validation only; the native run observes exit status and descriptors, not a physical heap trace."
    );
    Ok(0)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile typed-sequence requires Linux x86-64".into())
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_text(path: &Path, output: &Path) -> Result<u8, String> {
    let proof = checked(path).map_err(|why| match why {
        Failure::Source(error) => error.human(path),
        Failure::Proof(failure) => format!(
            "{}: {}: {}",
            path.display(),
            failure.status(),
            failure.describe()
        ),
    })?;
    #[cfg(feature = "legacy-cranelift")]
    {
        build_legacy_text(proof, output)
    }
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        reject_legacy_native("build --profile text", proof, output)
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_own_text_profile(path: &Path, output: &Path) -> Result<u8, String> {
    let proof = checked(path).map_err(|why| match why {
        Failure::Source(error) => error.human(path),
        Failure::Proof(failure) => format!(
            "{}: {}: {}",
            path.display(),
            failure.status(),
            failure.describe()
        ),
    })?;
    #[cfg(feature = "own-o0-text-profile-experimental")]
    {
        let report = rable_codegen::build_own_text_profile(&proof, output)?;
        Ok(print_text_report(output, report))
    }
    #[cfg(not(feature = "own-o0-text-profile-experimental"))]
    {
        let _ = (proof, output);
        Err("own O0 text profile unavailable: use a Linux x86-64 CLI with the own-o0-text-profile-experimental feature; no backend fallback".into())
    }
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_own_text_profile(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("own O0 text profile requires Linux x86-64; no backend fallback".into())
}

#[cfg(all(
    feature = "legacy-cranelift",
    target_os = "linux",
    target_arch = "x86_64"
))]
fn build_legacy_text(proof: VerifiedSequenceModule, output: &Path) -> Result<u8, String> {
    let report = rable_codegen::build_text_elf(&proof, output)?;
    Ok(print_text_report(output, report))
}

#[cfg(all(
    any(
        feature = "legacy-cranelift",
        feature = "own-o0-text-profile-experimental"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
fn print_text_report(output: &Path, report: rable_codegen::TextArtifactReport) -> u8 {
    println!(
        "built {}: bounded closed text profile; {} complete modeled allocation histories (maximum {} positive growth responses), {} short completed and {} short exhausted histories; modeled ordinary exit {}",
        output.display(),
        report.modeled_histories,
        report.max_growth_responses,
        report.short_complete,
        report.short_exhausted,
        report.modeled_normal_status
    );
    println!(
        "Exact finite decoded-image validation; the emitted artifact was not executed during compilation."
    );
    0
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_text(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile text requires Linux x86-64".into())
}

/// Exact scoped-loan route. Publication uses finite model validation, not a
/// controlled host run. Other build commands retain their existing policy.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_scoped_loan(path: &Path, output: &Path) -> Result<u8, String> {
    build_scoped_loan_selected(path, output, false)
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_own_scoped_loan(path: &Path, output: &Path) -> Result<u8, String> {
    build_scoped_loan_selected(path, output, true)
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn build_scoped_loan_selected(path: &Path, output: &Path, own: bool) -> Result<u8, String> {
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let proof = checked(path).map_err(|why| match why {
        Failure::Source(error) => error.human(path),
        Failure::Proof(failure) => format!(
            "{}: {}: {}",
            path.display(),
            failure.status(),
            failure.describe()
        ),
    })?;
    if own {
        #[cfg(feature = "own-o0-scoped-profile-experimental")]
        {
            let report = rable_codegen::build_own_scoped_loan_profile(&proof, output)?;
            return Ok(print_scoped_report(output, report));
        }
        #[cfg(not(feature = "own-o0-scoped-profile-experimental"))]
        {
            let _ = (proof, output);
            return Err("own O0 scoped-loan profile unavailable: use a Linux x86-64 CLI with the own-o0-scoped-profile-experimental feature; no backend fallback".into());
        }
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        build_legacy_scoped_loan(proof, output)
    }
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        reject_legacy_native("build --profile scoped-loan", proof, output)
    }
}

#[cfg(all(
    feature = "legacy-cranelift",
    target_os = "linux",
    target_arch = "x86_64"
))]
fn build_legacy_scoped_loan(proof: VerifiedSequenceModule, output: &Path) -> Result<u8, String> {
    let report = rable_codegen::build_scoped_loan_elf(&proof, output)?;
    Ok(print_scoped_report(output, report))
}
#[cfg(all(
    any(
        feature = "legacy-cranelift",
        feature = "own-o0-scoped-profile-experimental"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
fn print_scoped_report(output: &Path, report: rable_codegen::ScopedLoanArtifactReport) -> u8 {
    println!(
        "built {}: scoped-loan profile; {} complete and {} shorter modeled allocation histories (maximum {} positive growth responses); modeled ordinary exit {}",
        output.display(),
        report.modeled_histories,
        report.shorter_histories,
        report.max_growth_responses,
        report.modeled_normal_status
    );
    println!(
        "Bounded scoped-loan model validation only; this build did not execute the generated ELF."
    );
    0
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_scoped_loan(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile scoped-loan requires Linux x86-64".into())
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_own_scoped_loan(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("own O0 scoped-loan profile requires Linux x86-64; no backend fallback".into())
}

/// Explicit own O0 route only, after the existing implicit claims have
/// either rejected or declined. Reuse the original closed-main sequence
/// proof and exact composed mixed mutation classifier. No ordinary or
/// other sequence producer may retry rejected proof or model evidence.
#[cfg(all(
    feature = "own-o0-typed-mutation-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn build_own_typed_mutation(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_codegen::{
        OwnO0EffectObjectRoute, compile_experimental_own_typed_mutation_linked,
        publish_experimental_own_typed_mutation_linked,
    };
    use rable_logic::{prepare_composed_mutation_graph, prepare_composed_mutation_machine_layout};
    let proof = checked(path).map_err(|why| match why {
        Failure::Source(error) => error.human(path),
        Failure::Proof(failure) => format!(
            "{}: {}: {}",
            path.display(),
            failure.status(),
            failure.describe()
        ),
    })?;
    if proof.module().functions.len() < 2
        || !rable_codegen::composed_mixed_mutation_profile(&proof)?
    {
        return Err(
            "own O0 typed-mutation requires a composed mixed mutation graph; no backend fallback"
                .into(),
        );
    }
    let graph = prepare_composed_mutation_graph(&proof)
        .map_err(|why| format!("composed mutation graph: {why:?}"))?;
    let plan = prepare_composed_mutation_machine_layout(&graph)
        .map_err(|why| format!("composed mutation machine preparation: {why:?}"))?;
    let route = OwnO0EffectObjectRoute::TypedMutation;
    let artifact = compile_experimental_own_typed_mutation_linked(&plan, route)
        .map_err(|why| format!("codegen: {why}"))?;
    publish_experimental_own_typed_mutation_linked(&artifact, &plan, route, output)
        .map_err(|why| format!("codegen: {why}"))?;
    let (full, short) = artifact.report().history_counts();
    println!(
        "built {} with explicit own O0 route typed-mutation ({full} full and {short} shorter modeled allocation histories, modeled statuses {:?}; no generated process)",
        output.display(),
        artifact.report().checked_statuses()
    );
    Ok(0)
}

#[cfg(not(all(
    feature = "own-o0-typed-mutation-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
pub(super) fn build_own_typed_mutation(_path: &Path, _output: &Path) -> Result<u8, String> {
    super::Backend::Own(super::OwnRoute::TypedMutation).check_available()?;
    Err("own O0 typed-mutation unavailable".into())
}

/// Explicit original Text-only proof route. No Append or legacy producer:
/// use the same checked sequence proof and the original distinct Text graph
/// classification, then require the exact bounded sealed Text layout.
#[cfg(all(
    feature = "own-o0-typed-text-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn build_own_typed_text(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_codegen::{
        compile_experimental_own_typed_text_linked, publish_experimental_own_typed_text_linked,
    };
    use rable_logic::{
        prepare_composed_byte_graph, prepare_composed_text_graph,
        prepare_composed_text_machine_layout, prepare_native_sequence_layout,
    };
    let proof = checked(path).map_err(|why| match why {
        Failure::Source(error) => error.human(path),
        Failure::Proof(failure) => format!(
            "{}: {}: {}",
            path.display(),
            failure.status(),
            failure.describe()
        ),
    })?;
    // Classify all stored operations, including dormant blocks/functions.
    // The original legacy route selects a separate Append gate; this
    // explicit own route does not implement that gate and must refuse it.
    if proof
        .module()
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.ops)
        .any(|op| matches!(op, rable_mir::owned_sequence::Op::TextAppend { .. }))
    {
        return Err("own O0 typed-text does not admit Append; no backend fallback".into());
    }
    if prepare_composed_byte_graph(&proof).is_ok() || prepare_native_sequence_layout(&proof).is_ok()
    {
        return Err(
            "own O0 typed-text requires a distinct checked text graph; no backend fallback".into(),
        );
    }
    let graph =
        prepare_composed_text_graph(&proof).map_err(|why| format!("text graph: {why:?}"))?;
    let plan = prepare_composed_text_machine_layout(&graph)
        .map_err(|why| format!("text machine layout: {why:?}"))?;
    // The immutable artifact additionally enforces the original narrow
    // independent check_scope and all proof/source/decoded/runtime histories.
    let artifact = compile_experimental_own_typed_text_linked(&plan)
        .map_err(|why| format!("codegen: {why}"))?;
    publish_experimental_own_typed_text_linked(&artifact, &plan, output)
        .map_err(|why| format!("codegen: {why}"))?;
    let (full, short) = artifact.report().history_counts();
    println!(
        "built {} with explicit own O0 route typed-text ({full} full and {short} shorter modeled allocation histories, modeled statuses {:?}; finite model-only, no native readiness or generated process)",
        output.display(),
        artifact.report().checked_statuses()
    );
    println!(
        "Bounded Text conversion/move/UTF8 only; output mode 0755 subject to umask, not legacy text profile parity."
    );
    Ok(0)
}

#[cfg(not(all(
    feature = "own-o0-typed-text-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
pub(super) fn build_own_typed_text(_path: &Path, _output: &Path) -> Result<u8, String> {
    super::Backend::Own(super::OwnRoute::TypedText).check_available()?;
    Err("own O0 typed-text unavailable".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::Ty;
    use rable_mir::owned_sequence::{
        Block, CallArg, CallDest, CapacityTerm, Effect, Exit, LocalDecl, Op, Operand, OwnerOrigin,
        OwnerRelation, OwnerState, OwnerType, PrefixTerm, ReturnRelation, SequenceFunction,
    };

    #[cfg(all(
        not(feature = "legacy-cranelift"),
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    #[test]
    fn own_only_sequence_builds_check_original_proof_and_never_publish() {
        type Build = fn(&Path, &Path) -> Result<u8, String>;
        let vector = r#"
            #[verified] fn main()->u8 effects [Alloc] ensures{result==157}
            {let v:Vec<i32>=vec_empty::<i32>();vec_drop(v);return 157;}
        "#;
        let text = r#"
            #[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43} {
              let mut v:Vec<u8>=vec_empty::<u8>();
              let ready:bool=vec_try_reserve(&mut v,2);if ready{}else{vec_drop(v);return 20;}
              let p0:bool=vec_try_push(&mut v,194);
              let p1:bool=vec_try_push(&mut v,128);
              match string_try_from_utf8(v) {
                Result::<String,Vec<u8>>::Ok(t)=>{let n:u64=string_byte_len(&t);string_drop(t);return 42;},
                Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);return 43;},
              }
            }
        "#;
        let loan = r#"
            #[verified] fn inspect(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
            #[verified] fn main()->u8 effects [Alloc] ensures{result==91}
            {let values:Vec<u8>=vec_empty::<u8>();inspect(&values);vec_drop(values);return 91;}
        "#;
        let routes: [(Build, &str, String, bool); 3] = [
            (
                build,
                vector,
                vector.replace("result==157", "result==158"),
                true,
            ),
            (
                build_text,
                text,
                text.replace("result==20 || result==42 || result==43", "result==43"),
                false,
            ),
            (
                build_scoped_loan,
                loan,
                loan.replace("result==91", "result==90"),
                true,
            ),
        ];
        for (compile, source, wrong, checks_output_first) in routes {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("main.rb");
            let output = dir.path().join("out");
            std::fs::write(&path, source).unwrap();
            let result = checked(&path);
            assert!(result.is_ok());
            let report = json_report(&path, &result);
            assert!(report.contains("\"proof_verified\":true"));
            assert!(report.contains("\"admitted\":false"));
            let unavailable = compile(&path, &output).unwrap_err();
            assert!(unavailable.contains("legacy-cranelift"), "{unavailable}");
            assert!(std::fs::symlink_metadata(&output).is_err());

            std::fs::write(&path, wrong).unwrap();
            let error = compile(&path, &output).unwrap_err();
            assert!(error.contains(": refuted:"), "{error}");
            assert!(!error.contains("legacy-cranelift"), "{error}");
            assert!(std::fs::symlink_metadata(&output).is_err());

            // Match the existing route's proof/output-check precedence.
            std::fs::write(&output, b"preserve").unwrap();
            let error = compile(&path, &output).unwrap_err();
            if checks_output_first {
                assert!(error.contains("output already exists"), "{error}");
            } else {
                assert!(error.contains(": refuted:"), "{error}");
            }
            assert_eq!(std::fs::read(&output).unwrap(), b"preserve");

            std::fs::write(&path, source).unwrap();
            let error = compile(&path, &output).unwrap_err();
            if checks_output_first {
                assert!(error.contains("output already exists"), "{error}");
            } else {
                assert!(error.contains("legacy-cranelift"), "{error}");
            }
            assert_eq!(std::fs::read(&output).unwrap(), b"preserve");
        }
    }

    #[test]
    fn loan_profile_identifies_proof_only_result_and_preserves_no_execution() {
        let source = r#"
            #[verified] fn inspect(v:&Vec<i16>)->u8 effects [Alloc]
            ensures{result==42}
            {let n:u64=vec_len(v);return 42;}
            #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
            {
              let values:Vec<i16>=vec_empty::<i16>();
              let answer:u8=inspect(&values);
              vec_drop(values);return answer;
            }
        "#;
        let module =
            rable_mir::owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = verify_sequence_module(&module).unwrap();
        let report = json_report(Path::new("loan.rb"), &Ok(proof));
        assert!(report.contains(LOAN_PROFILE));
        assert!(report.contains("\"proof_verified\":true"));
        assert!(report.contains("\"admitted\":false"));
        assert!(report.contains("\"execution_supported\":false"));
        let wrong = source.replacen("ensures{result==42}", "ensures{result==43}", 1);
        let module =
            rable_mir::owned_sequence::lower_module(&rable_syntax::parse(&wrong).unwrap()).unwrap();
        let error = verify_sequence_module(&module).unwrap_err();
        let report = json_report(
            Path::new("loan.rb"),
            &Err(Failure::Proof(Box::new(ProofFailure::new(
                error,
                &module,
                &[],
            )))),
        );
        assert!(report.contains(LOAN_PROFILE));
        assert!(report.contains("\"proof_verified\":false"));
        assert!(report.contains("\"mode\":\"share\""));
        assert!(report.contains("\"admitted\":false"));
    }

    #[test]
    fn utf8_owner_profile_reports_flavor_without_executable_admission() {
        let source = r#"
            #[verified] fn keep(text:String)->String effects [Alloc]
            ensures{proof_same_owner(result,old(text))}
            ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
            {return text;}
            #[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==99}
            {
              let mut bytes:Vec<u8>=vec_empty::<u8>();
              let ready:bool=vec_try_reserve(&mut bytes,1);
              if ready {} else {vec_drop(bytes);return 20;}
              let added:bool=vec_try_push(&mut bytes,65);
              if added {} else {vec_drop(bytes);return 99;}
              match string_try_from_utf8(bytes) {
                Result::<String,Vec<u8>>::Ok(text)=>{
                  let returned:String=keep(text);
                  let n:u64=string_byte_len(&returned);
                  let raw:Vec<u8>=string_into_bytes(returned);
                  vec_drop(raw);return 42;
                },
                Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);return 99;},
              }
            }
        "#;
        let lower = |text| {
            rable_mir::owned_sequence::lower_module(&rable_syntax::parse(text).unwrap()).unwrap()
        };
        let module = lower(source);
        let proof = verify_sequence_module(&module).unwrap();
        assert_eq!(text_event_count(&proof), 2);
        let report = json_report(Path::new("text.rb"), &Ok(proof));
        assert!(report.contains(TEXT_PROFILE));
        assert!(report.contains("\"proof_verified\":true"));
        assert!(report.contains("\"admitted\":false"));
        assert!(report.contains("\"execution_supported\":false"));
        assert!(report.contains("\"modeled_text_conversion_events\":2"));
        let wrong = source.replace(
            "proof_cap(result)==proof_cap(old(text))",
            "proof_cap(result)==0",
        );
        assert_ne!(source, wrong);
        let module = lower(&wrong);
        let error = verify_sequence_module(&module).unwrap_err();
        let report = json_report(
            Path::new("text.rb"),
            &Err(Failure::Proof(Box::new(ProofFailure::new(
                error,
                &module,
                &[],
            )))),
        );
        assert!(report.contains(TEXT_PROFILE));
        assert!(report.contains("\"proof_verified\":false"));
        assert!(report.contains("\"flavor\":\"utf8-text\""));
        assert!(report.contains("\"admitted\":false"));
        assert!(report.contains("\"modeled_text_conversion_events\":null"));
    }

    // Exercise the real typed proof result before the owner source grammar
    // is enabled. No artificial source admission or fabricated diagnostic.
    fn transfer(wrong: bool) -> SequenceModule {
        let own = LocalDecl {
            kind: LocalKind::Owner(OwnerType::vector(0)),
            mutable: true,
        };
        let immutable = LocalDecl {
            kind: LocalKind::Owner(OwnerType::vector(0)),
            mutable: false,
        };
        let literal = |value| Operand::Literal {
            shape: 0,
            value: Value::U64(value),
        };
        let relation = if wrong {
            OwnerState {
                capacity: CapacityTerm::Literal(0),
                prefix: PrefixTerm::Literal(vec![]),
            }
        } else {
            OwnerState {
                capacity: CapacityTerm::OldCapacity(0),
                prefix: PrefixTerm::OldPrefix(0),
            }
        };
        SequenceModule {
            shapes: vec![Ty::U64, Ty::Bool],
            entry: 0,
            functions: vec![
                SequenceFunction {
                    name: "main".into(),
                    params: vec![],
                    entry: 0,
                    locals: vec![
                        own,
                        LocalDecl {
                            kind: LocalKind::Value(1),
                            mutable: true,
                        },
                        immutable,
                    ],
                    blocks: vec![Block {
                        ops: vec![
                            Op::Empty { owner: 0 },
                            Op::ReserveTo {
                                owner: 0,
                                target: literal(1),
                                success: 1,
                            },
                            Op::Push {
                                owner: 0,
                                value: literal(u64::MAX),
                                success: 1,
                            },
                            Op::Call {
                                callee: 1,
                                args: vec![CallArg::Take(0), CallArg::Copy(literal(u64::MAX - 1))],
                                dest: CallDest::Owner(2),
                            },
                            Op::Drop { owner: 2 },
                        ],
                        exit: Exit::Return(None),
                    }],
                    result: FunctionResult::Unit,
                    effects: vec![Effect::Alloc],
                    returns: ReturnRelation::Unit,
                },
                SequenceFunction {
                    name: "transfer".into(),
                    params: vec![0, 1],
                    entry: 0,
                    locals: vec![
                        immutable,
                        LocalDecl {
                            kind: LocalKind::Value(0),
                            mutable: false,
                        },
                    ],
                    blocks: vec![Block {
                        ops: vec![],
                        exit: Exit::ReturnOwner(0),
                    }],
                    result: FunctionResult::Owner(OwnerType::vector(0)),
                    effects: vec![Effect::Alloc],
                    returns: ReturnRelation::Owner(OwnerRelation {
                        origin: OwnerOrigin::TransferParam(0),
                        states: vec![relation],
                    }),
                },
            ],
        }
    }

    #[test]
    fn typed_owner_refutation_has_exact_site_old_snapshot_and_actual_return() {
        let module = transfer(true);
        let error = verify_sequence_module(&module).unwrap_err();
        let failure = ProofFailure::new(error, &module, &[]);
        assert_eq!(failure.status(), "refuted");
        assert_eq!(failure.function.as_deref(), Some("transfer"));
        let report = json_report(
            Path::new("typed.rb"),
            &Err(Failure::Proof(Box::new(failure))),
        );
        assert!(report.contains(OWNER_PROFILE), "{report}");
        assert!(report.contains("\"status\":\"refuted\",\"admitted\":false,\"proof_verified\":false,\"execution_supported\":false"), "{report}");
        assert!(
            report.contains("\"function\":\"transfer\"")
                && report.contains("\"site\":{\"function_id\":1,\"activation\":1"),
            "{report}"
        );
        assert!(
            report.contains(
                "\"modeled_owner_return\":{\"callers\":[{\"function_id\":0,\"activation\":0"
            ),
            "{report}"
        );
        assert!(report.contains("\"arguments\":[{\"mode\":\"take\",\"owner\":{\"identity\":0,\"shape_id\":0,\"shape\":\"U64\",\"capacity\":1,\"initialized_length\":1,\"initialized_prefix\":[{\"kind\":\"u64\",\"value\":\"18446744073709551615\"}]}"), "{report}");
        assert!(report.contains("\"mode\":\"copy\",\"shape_id\":0,\"shape\":\"U64\",\"value\":{\"kind\":\"u64\",\"value\":\"18446744073709551614\"}"), "{report}");
        assert!(report.contains("\"actual\":{\"mode\":\"owner\",\"owner\":{\"identity\":0,\"shape_id\":0,\"shape\":\"U64\",\"capacity\":1,\"initialized_length\":1"), "{report}");
        assert!(
            report.contains("\"normal_paths\":null")
                && report.contains("\"modeled_owner_call_events\":null"),
            "{report}"
        );
    }

    #[test]
    fn owner_trace_counts_and_reached_function_counts_include_owner_returns() {
        let proof = verify_sequence_module(&transfer(false)).unwrap();
        assert_eq!(owner_event_counts(&proof), (2, 2));
        assert_eq!(reached(&proof), BTreeSet::from([0, 1]));
        let report = json_report(Path::new("typed.rb"), &Ok(proof));
        assert!(report.contains(OWNER_PROFILE), "{report}");
        assert!(
            report.contains("\"normal_paths\":2,\"observed_return_count\":1"),
            "{report}"
        );
        assert!(report.contains("\"declaration_count\":2,\"reachable_function_count\":2,\"unreached_function_count\":0"), "{report}");
        assert!(
            report.contains("\"modeled_owner_call_events\":2,\"modeled_owner_return_events\":2"),
            "{report}"
        );
        assert!(report.contains("\"modeled_owner_return\":null"), "{report}");
        assert!(
            report.contains(
                "\"admitted\":false,\"proof_verified\":true,\"execution_supported\":false"
            ),
            "{report}"
        );
    }
}
