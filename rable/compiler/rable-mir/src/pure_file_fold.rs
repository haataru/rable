//! Checked ordinary source projection for a bounded acquired-file fold.
//! Nothing here acquires bytes, observes a file, admits an effectful driver,
//! issues a proof token or exposes native execution. The caller must separately
//! establish the actual acquisition and exact ordered chunk schedule.
use crate::pure_stream_transition::{mentions, substitute};
use crate::{Function, Program, RawModuleUnit, Ty, lower};
use rable_syntax::{
    self as ast, BinOp, Diagnostic, Expr, ExprKind as E, Span, Stmt, StmtKind, Type,
};
use std::collections::BTreeSet;

const INIT: &str = "fold_init";
const STEP: &str = "fold_step";
const FINISH: &str = "fold_finish";
const STEP_WRAPPER: &str = "__rable_file_fold_step";
const FINISH_WRAPPER: &str = "__rable_file_fold_finish";
mod path_buffer;
mod path_image;
mod path_report;
mod report;
pub use path_buffer::{
    PATH_BUFFER_MAX_INPUT, PATH_BUFFER_MAX_OUTPUT, PathBuffer, lower_path_buffer_standalone,
};
pub use path_image::{
    PATH_IMAGE_MAX_BYTES, PATH_IMAGE_WORDS, PathImage, PathImageEntries, PathImageModuleSource,
    lower_path_image_project, lower_path_image_standalone,
};
pub use path_report::{
    PATH_REPORT_MAX_INPUT, PATH_REPORT_MAX_OUTPUT, PATH_REPORT_MAX_PATH, PathFileReport,
    lower_path_report_standalone,
};
pub use report::{PureFileFoldReport, lower_report_standalone};
const MAX_CONTRACT_NODES: usize = 200_000;
pub const MAX_CHUNK_BYTES: u64 = 16;
pub const MAX_APPLICATION_STATUS: u8 = 127;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PureFileFold {
    original: ast::Program,
    projection: Program,
    init: usize,
    original_step: usize,
    step: usize,
    original_finish: usize,
    finish: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct FileFoldEntries<'a> {
    pub init: &'a Function,
    pub original_step: &'a Function,
    pub step: &'a Function,
    pub original_finish: &'a Function,
    pub finish: &'a Function,
    pub state_ty: &'a Ty,
}

impl PureFileFold {
    pub fn projection(&self) -> &Program {
        &self.projection
    }

    /// Reconstruct the complete ordinary graph, exact wrappers, contracts,
    /// declaration identities and selected indices from retained resolved
    /// source. No caller-supplied MIR graph, state or result is trusted.
    pub fn checked_entries(&self) -> Result<FileFoldEntries<'_>, String> {
        let rebuilt = transform(&self.original)
            .map_err(|why| format!("file fold projection reconstruction: {why:?}"))?;
        if self != &rebuilt {
            return Err("file fold projection differs from its exact reconstruction".into());
        }
        self.entries()
    }

    fn entries(&self) -> Result<FileFoldEntries<'_>, String> {
        let get = |index: usize, name: &str| {
            self.projection
                .functions
                .get(index)
                .filter(|f| f.name == name)
                .ok_or("missing exact file fold entry")
        };
        let init = get(self.init, INIT)?;
        let original_step = get(self.original_step, STEP)?;
        let step = get(self.step, STEP_WRAPPER)?;
        let original_finish = get(self.original_finish, FINISH)?;
        let finish = get(self.finish, FINISH_WRAPPER)?;
        let state = &init.ret;
        let Ty::Record { fields, .. } = state else {
            return Err("file fold State must be one nominal record".into());
        };
        if !(1..=8).contains(&fields.len())
            || fields
                .iter()
                .any(|(_, ty)| !ty.is_integer() && *ty != Ty::Bool)
            || state.record_layout().is_none()
            || !signature(init, &[], state)
            || !signature(original_step, &[state, &Ty::U64, &Ty::U64, &Ty::U64], state)
            || !signature(step, &[state, &Ty::U64, &Ty::U64, &Ty::U64], state)
            || !signature(original_finish, &[state], &Ty::U8)
            || !signature(finish, &[state], &Ty::U8)
        {
            return Err(
                "file fold requires exact verified total entries and 1..=8 flat scalar Copy fields"
                    .into(),
            );
        }
        Ok(FileFoldEntries {
            init,
            original_step,
            step,
            original_finish,
            finish,
            state_ty: state,
        })
    }
}

fn signature(f: &Function, params: &[&Ty], ret: &Ty) -> bool {
    f.verified
        && f.total
        && &f.ret == ret
        && f.params.len() == params.len()
        && f.params.iter().enumerate().all(|(i, &id)| {
            !f.params[..i].contains(&id)
                && f.locals
                    .get(id)
                    .is_some_and(|l| !l.mutable && &l.ty == params[i])
        })
}

fn err(span: Span, message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        span,
        message: message.into(),
    }]
}
fn expr(span: Span, kind: E) -> Expr {
    Expr { span, kind }
}
fn var(span: Span, name: &str) -> Expr {
    expr(span, E::Var(name.into()))
}
fn int(span: Span, value: u64) -> Expr {
    expr(span, E::Int(value.into()))
}
fn le(span: Span, left: Expr, right: Expr) -> Expr {
    expr(span, E::Binary(BinOp::Le, Box::new(left), Box::new(right)))
}
fn ordinary_source(f: &ast::Function) -> bool {
    !f.is_generic()
        && f.verified
        && f.total
        && f.effects.is_empty()
        && !matches!(f.name.as_str(), "main" | STEP_WRAPPER | FINISH_WRAPPER)
}
fn immutable_params(f: &ast::Function) -> bool {
    f.params
        .iter()
        .enumerate()
        .all(|(i, p)| !p.mutable && f.params[..i].iter().all(|q| q.name != p.name))
}
fn wrapper(
    name: &str,
    callee: &ast::Function,
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
) -> ast::Function {
    let span = Span::default();
    ast::Function {
        name: name.into(),
        generics: vec![],
        const_generics: vec![],
        params: callee.params.clone(),
        ret: callee.ret.clone(),
        total: true,
        verified: true,
        effects: vec![],
        requires,
        ensures,
        decreases: None,
        body: vec![Stmt {
            span,
            kind: StmtKind::Return(Some(expr(
                span,
                E::Call(
                    callee.name.clone(),
                    callee.params.iter().map(|p| var(span, &p.name)).collect(),
                ),
            ))),
        }],
        span,
    }
}

// Shared exact invariant extraction. The output adapter must use exactly
// the existing state-only (not mixed input/state) scope and capture rules.
fn extract_state_invariant(
    step: &ast::Function,
    state: &ast::Param,
    constants: &BTreeSet<&str>,
    remaining: &mut usize,
) -> Result<Vec<Expr>, Vec<Diagnostic>> {
    let mut invariant = vec![];
    for clause in &step.requires {
        let mut state_seen = false;
        let mut input_seen = false;
        mentions(
            clause,
            &state.name,
            &step.params[1..],
            1,
            remaining,
            &mut state_seen,
            &mut input_seen,
        )
        .map_err(|why| err(clause.span, format!("file fold contract: {why}")))?;
        if state_seen && !input_seen {
            invariant.push(
                substitute(
                    clause,
                    &state.name,
                    &var(clause.span, &state.name),
                    constants,
                    1,
                    remaining,
                )
                .map_err(|why| err(clause.span, format!("file fold invariant: {why}")))?,
            );
        }
    }
    Ok(invariant)
}

fn transform(original: &ast::Program) -> Result<PureFileFold, Vec<Diagnostic>> {
    let span = Span::default();
    let fail = |message: &str| err(span, message);
    // First staged graph uses only non-generic ordinary functions, including
    // dead declarations. No discarded generic template, method metadata or
    // alternate main may hide a deferred effect or unsupported body.
    if original.functions.iter().any(|f| !ordinary_source(f))
        || !original.scalar_only_generic_functions.is_empty()
        || original.trait_metadata != ast::TraitMetadata::default()
    {
        return Err(fail(
            "file fold requires only verified total effect-free ordinary non-generic functions",
        ));
    }
    // Check the entire original graph before adding any private declaration.
    // A user body (even a dormant helper) cannot gain a previously missing
    // callee by referring to the compiler-generated names. No ordinary
    // source error or unknown function may be repaired by wrapper insertion.
    let source_projection = lower(original)?;
    if source_projection.functions.len() != original.functions.len()
        || source_projection
            .functions
            .iter()
            .any(|f| !f.total || !f.verified)
    {
        return Err(fail(
            "file fold must lower all original source declarations before adding wrappers",
        ));
    }
    let select = |name| {
        let mut matches = original
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == name);
        let selected = matches
            .next()
            .ok_or_else(|| fail("missing actual file fold root"))?;
        if matches.next().is_some() {
            return Err(fail("ambiguous file fold root"));
        }
        Ok(selected)
    };
    let (init_index, init) = select(INIT)?;
    let (step_index, step) = select(STEP)?;
    let (_, finish) = select(FINISH)?;
    if !init.params.is_empty()
        || !init.requires.iter().all(|e| e.kind == E::Bool(true))
        || !matches!(&init.ret, Type::Named(_, args) if args.is_empty())
        || !immutable_params(step)
        || !immutable_params(finish)
        || step.ret != init.ret
        || finish.ret != Type::U8
    {
        return Err(fail("invalid file fold init, step or finish declaration"));
    }
    let [state, lo, hi, used] = step.params.as_slice() else {
        return Err(fail("file fold step needs State and three u64 arguments"));
    };
    let [finish_state] = finish.params.as_slice() else {
        return Err(fail("file fold finish needs exactly State"));
    };
    if state.ty != init.ret
        || finish_state.ty != init.ret
        || ![lo, hi, used].iter().all(|p| p.ty == Type::U64)
    {
        return Err(fail(
            "file fold requires one exact nominal State and u64 packed words/extent",
        ));
    }
    let constants = original
        .constants
        .iter()
        .map(|c| c.name.as_str())
        .collect::<BTreeSet<_>>();
    // Moving a state-only predicate into finish's scope must not capture an
    // actual global constant by the differently named state parameter.
    if constants.contains(finish_state.name.as_str()) || constants.contains(state.name.as_str()) {
        return Err(fail("file fold state parameter must not shadow a constant"));
    }
    let mut remaining = MAX_CONTRACT_NODES;
    let invariant = extract_state_invariant(step, state, &constants, &mut remaining)?;
    let instantiate = |replacement: &Expr, remaining: &mut usize| {
        invariant
            .iter()
            .map(|e| {
                substitute(e, &state.name, replacement, &constants, 1, remaining)
                    .map_err(|why| err(e.span, format!("file fold invariant: {why}")))
            })
            .collect::<Result<Vec<_>, _>>()
    };
    // Init establishes I(result); each actual step preserves I(result).
    // No original requires or ensures are deleted. Neither mixed input/state
    // contracts nor finish-only requires become assumptions of the wrappers.
    let invariant_result = instantiate(&expr(span, E::Result), &mut remaining)?;
    let invariant_finish = instantiate(&var(span, &finish_state.name), &mut remaining)?;
    let mut step_requires = invariant.clone();
    step_requires.extend([
        le(span, int(span, 1), var(span, &used.name)),
        le(span, var(span, &used.name), int(span, MAX_CHUNK_BYTES)),
    ]);
    let step_wrapper = wrapper(STEP_WRAPPER, step, step_requires, invariant_result.clone());
    let finish_wrapper = wrapper(
        FINISH_WRAPPER,
        finish,
        invariant_finish,
        vec![le(
            span,
            expr(span, E::Result),
            int(span, MAX_APPLICATION_STATUS.into()),
        )],
    );
    let mut transformed = original.clone();
    transformed.functions[init_index]
        .ensures
        .extend(invariant_result.clone());
    transformed.functions[step_index]
        .ensures
        .extend(invariant_result);
    transformed.functions.extend([step_wrapper, finish_wrapper]);
    let projection = lower(&transformed)?;
    if projection.functions.len() != transformed.functions.len()
        || projection.functions.iter().any(|f| !f.total || !f.verified)
    {
        return Err(fail(
            "file fold must lower every ordinary declaration as verified and total",
        ));
    }
    let index = |name| {
        let mut matches = projection
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == name);
        let (index, _) = matches
            .next()
            .ok_or_else(|| fail("missing lowered file fold identity"))?;
        if matches.next().is_some() {
            return Err(fail("ambiguous lowered file fold identity"));
        }
        Ok(index)
    };
    let plan = PureFileFold {
        original: original.clone(),
        init: index(INIT)?,
        original_step: index(STEP)?,
        step: index(STEP_WRAPPER)?,
        original_finish: index(FINISH)?,
        finish: index(FINISH_WRAPPER)?,
        projection,
    };
    plan.entries().map_err(|why| err(span, why))?;
    Ok(plan)
}

/// A standalone parsed pure partition; no file syntax or acquisition authority.
pub fn lower_standalone(source: &ast::Program) -> Result<PureFileFold, Vec<Diagnostic>> {
    transform(source)
}

/// Select real declarations in the unelaborated root, then canonicalize the
/// whole project. Imported aliases cannot impersonate any declared fold root.
pub fn lower_project(units: Vec<RawModuleUnit>) -> Result<PureFileFold, Vec<Diagnostic>> {
    let mut seen = false;
    let original = crate::modules::resolve_project_modules_with(units, |path, _, parts| {
        if path.is_empty() {
            if seen
                || [INIT, STEP, FINISH]
                    .iter()
                    .any(|name| parts.functions.iter().filter(|f| f.name == *name).count() != 1)
            {
                return Err(err(
                    Span::default(),
                    "file fold requires three exact declared roots",
                ));
            }
            seen = true;
        }
        if parts.functions.iter().any(|f| !ordinary_source(f))
            || parts.method_calls
            || !parts.methods.is_empty()
            || parts.traits.pending_span().is_some()
        {
            return Err(err(
                Span::default(),
                "file fold project requires only ordinary verified total effect-free source declarations",
            ));
        }
        Ok(())
    })?;
    if !seen {
        return Err(err(Span::default(), "missing file fold root module"));
    }
    transform(&original)
}

#[cfg(test)]
mod tests {
    use super::*;
    const SOURCE: &str = r#"
        struct State { n:u64, flag:bool }
        #[verified] #[total] fn fold_init()->State { return new State{n:0,flag:false}; }
        #[verified] #[total] fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
            requires{s.n<=4096}
            requires{used>=1 && used<=16}
            requires{s.n+used<=4096}
        {return s;}
        #[verified] #[total] fn fold_finish(last:State)->u8
            requires{last.n<=4096}
            requires{last.flag}
            ensures{result<=127}
        {return 1;}
    "#;
    fn direct(source: &str) -> Result<PureFileFold, Vec<Diagnostic>> {
        lower_standalone(&rable_syntax::parse(source)?)
    }
    #[test]
    fn exact_reconstruction_and_unassumed_mixed_and_finish_requires() {
        let plan = direct(SOURCE).unwrap();
        let entries = plan.checked_entries().unwrap();
        assert_eq!(entries.init.ensures.len(), 1);
        assert_eq!(entries.original_step.requires.len(), 3);
        assert_eq!(entries.step.requires.len(), 3); // I + two domain predicates, not mixed
        assert_ne!(entries.original_step.requires, entries.step.requires);
        assert_eq!(entries.step.ensures.len(), 1);
        assert_eq!(entries.original_finish.requires.len(), 2);
        assert_eq!(entries.finish.requires.len(), 1); // I only, not flag
        assert_eq!(entries.finish.ensures.len(), 1);
        let mut bad = plan.clone();
        bad.projection.functions[bad.step].requires.pop();
        assert!(bad.checked_entries().is_err());
        let mut bad = plan.clone();
        bad.finish = bad.original_finish;
        assert!(bad.checked_entries().is_err());
        let mut bad = plan;
        bad.projection.functions[bad.original_step].ensures.clear();
        assert!(bad.checked_entries().is_err());
    }
    #[test]
    fn source_signature_effects_and_invariant_fail_closed() {
        for (old, new) in [
            ("used:u64", "used:u8"),
            ("last:State", "last:u64"),
            (
                "fn fold_init()->State",
                "fn fold_init()->State requires{false}",
            ),
            (
                "fn fold_finish(last:State)->u8",
                "fn fold_finish(last:State)->u8 effects [Io]",
            ),
            ("requires{s.n<=4096}", "requires{s.n+1<=4096}"),
        ] {
            let changed = SOURCE.replace(old, new);
            assert_ne!(SOURCE, changed);
            assert!(direct(&changed).is_err(), "accepted mutation {new}");
        }
        let wrong_nominal = format!(
            "struct Other {{ n:u64, flag:bool }}\n{}",
            SOURCE.replace("last:State", "last:Other")
        );
        assert!(direct(&wrong_nominal).is_err());
        let malformed_dead =
            format!("{SOURCE}\n#[verified] #[total] fn unused()->u8{{return missing;}}");
        assert!(direct(&malformed_dead).is_err());
        let unverified_dead = format!("{SOURCE}\n#[total] fn unused()->u8{{return 0;}}");
        assert!(direct(&unverified_dead).is_err());
        let invalid =
            format!("{SOURCE}\n#[verified] #[total] fn unused()->u8 effects [Alloc]{{return 0;}}");
        assert!(direct(&invalid).is_err());
        let invalid =
            format!("{SOURCE}\n#[verified] #[total] fn __rable_file_fold_step()->u8{{return 0;}}");
        assert!(direct(&invalid).is_err());
        let invalid = format!("{SOURCE}\n#[verified] #[total] fn main()->u8{{return 0;}}");
        assert!(direct(&invalid).is_err());
    }
    #[test]
    fn original_source_cannot_reference_future_private_wrappers() {
        let root_call = SOURCE.replace("{return 1;}", "{return __rable_file_fold_finish(last);}");
        let dormant_call = format!(
            "{SOURCE}\n#[verified] #[total] fn unused(s:State)->u8{{return __rable_file_fold_finish(s);}}"
        );
        let dormant_step = format!(
            "{SOURCE}\n#[verified] #[total] fn unused(s:State)->State{{return __rable_file_fold_step(s,0,0,1);}}"
        );
        for source in [root_call, dormant_call, dormant_step] {
            let parsed = rable_syntax::parse(&source).unwrap();
            // Errors must come from the original ordinary source, not a
            // private graph that could make the missing name resolve.
            let original = lower(&parsed).unwrap_err();
            assert_eq!(lower_standalone(&parsed).unwrap_err(), original);
            let project = lower_project(vec![RawModuleUnit {
                path: vec![],
                offset: 0,
                file: rable_syntax::parse_project_module(&source).unwrap(),
            }]);
            assert!(project.is_err());
        }
    }

    #[test]
    fn project_requires_declared_roots_and_preserves_ordinary_helper() {
        let root = format!(
            "mod support; use crate::support::identity;\n{}",
            SOURCE.replace("{return s;}", "{return identity(s);}")
        );
        // The helper uses a scalar instead so ordinary project privacy never
        // needs to expose the root State declaration across modules.
        let root = root.replace(
            "{return identity(s);}",
            "{return new State{n:identity(s.n),flag:s.flag};}",
        );
        let helper =
            "#[verified] #[total] pub fn identity(n:u64)->u64 ensures{result==n}{return n;}";
        let make = |root: &str| {
            vec![
                RawModuleUnit {
                    path: vec![],
                    offset: 0,
                    file: rable_syntax::parse_project_module(root).unwrap(),
                },
                RawModuleUnit {
                    path: vec!["support".into()],
                    offset: 0,
                    file: rable_syntax::parse_project_module(helper).unwrap(),
                },
            ]
        };
        let plan = lower_project(make(&root)).unwrap();
        assert!(plan.checked_entries().is_ok());
        assert_eq!(plan.projection().functions.len(), 6);
        let missing = root.replace("fn fold_finish", "fn another_finish");
        assert!(lower_project(make(&missing)).is_err());
    }
}
