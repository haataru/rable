//! Model-only report extension. The ordinary fold projection is unchanged.
//! A separate report projection proves that the same state invariant suffices
//! for formatting. No source body may refer to a generated wrapper.
use super::*;

const REPORT: &str = "fold_report";
const REPORT_WRAPPER: &str = "__rable_file_fold_report";

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PureFileFoldReport {
    fold: PureFileFold,
    projection: Program,
    report: usize,
    original_report: usize,
}
impl PureFileFoldReport {
    pub fn fold(&self) -> &PureFileFold {
        &self.fold
    }
    pub fn projection(&self) -> &Program {
        &self.projection
    }
    pub fn checked_entry(&self) -> Result<&Function, String> {
        self.fold.checked_entries()?;
        let rebuilt = lower_report_standalone(&self.fold.original)
            .map_err(|why| format!("fold report reconstruction: {why:?}"))?;
        if self != &rebuilt {
            return Err("file fold report differs from exact reconstruction".into());
        }
        self.entry()
    }
    fn entry(&self) -> Result<&Function, String> {
        let selected = self
            .projection
            .functions
            .get(self.report)
            .filter(|f| f.name == REPORT_WRAPPER)
            .ok_or("missing fold report wrapper")?;
        let original = self
            .projection
            .functions
            .get(self.original_report)
            .filter(|f| f.name == REPORT)
            .ok_or("missing fold report declaration")?;
        if original == selected {
            return Err("fold report wrapper aliases original".into());
        }
        let state = self.fold.entries()?.state_ty;
        let Ty::Record { fields, .. } = &selected.ret else {
            return Err("fold report result not a nominal record".into());
        };
        let shape = [("lo", Ty::U64), ("hi", Ty::U64), ("used", Ty::U64)];
        if fields.len() != shape.len()
            || fields
                .iter()
                .zip(shape)
                .any(|((name, t), (expected, ty))| name != expected || *t != ty)
            || !signature(selected, &[state], &selected.ret)
            || !signature(original, &[state], &selected.ret)
        {
            return Err(
                "file fold report requires exact State and return {lo:u64, hi:u64, used:u64}"
                    .into(),
            );
        }
        let calls = selected
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| match s {
                crate::Statement::Call { function, .. } => Some(function.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        if calls != [REPORT] {
            return Err("fold report wrapper does not call exact source once".into());
        }
        Ok(selected)
    }
}

/// Construct a separately sealed pure report plan. The old fold finish still
/// returns the independent application status. The report consumes its final
/// immutable State after success; it cannot change the fold or read a file.
pub fn lower_report_standalone(
    source: &ast::Program,
) -> Result<PureFileFoldReport, Vec<Diagnostic>> {
    let span = Span::default();
    let fail = |m| err(span, m);
    if source.functions.iter().any(|f| f.name == REPORT_WRAPPER) {
        return Err(fail("file fold source contains reserved report wrapper"));
    }
    let fold = lower_standalone(source)?;
    let root = |name| {
        source
            .functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| fail("missing exact file fold report declaration"))
    };
    let step = root(STEP)?;
    let report = root(REPORT)?;
    let [state, ..] = step.params.as_slice() else {
        return Err(fail("missing exact file fold state"));
    };
    let [param] = report.params.as_slice() else {
        return Err(fail("fold report requires exactly one State parameter"));
    };
    if param.ty != state.ty
        || !immutable_params(report)
        || !matches!(&report.ret,Type::Named(_,args) if args.is_empty())
    {
        return Err(fail(
            "fold report requires immutable exact State and nominal report result",
        ));
    }
    let constants = source
        .constants
        .iter()
        .map(|c| c.name.as_str())
        .collect::<BTreeSet<_>>();
    if constants.contains(param.name.as_str()) || constants.contains(state.name.as_str()) {
        return Err(fail("file fold report state must not shadow a constant"));
    }
    // The fold graph contains the original report declaration but must not
    // invoke it from any source call. Only this model's final report wrapper
    // may do so, after the complete successful acquisition/fold.
    if fold.projection().functions.iter().any(|f| {
        f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|stmt| matches!(stmt,crate::Statement::Call{function,..} if function==REPORT))
    }) {
        return Err(fail(
            "file fold report root may be called only after the completed fold",
        ));
    }
    let mut budget = MAX_CONTRACT_NODES;
    let invariant = extract_state_invariant(step, state, &constants, &mut budget)?;
    let requires = invariant
        .iter()
        .map(|e| {
            substitute(
                e,
                &state.name,
                &var(e.span, &param.name),
                &constants,
                1,
                &mut budget,
            )
            .map_err(|why| err(e.span, format!("file fold report invariant: {why}")))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let used = expr(
        span,
        E::Field(Box::new(expr(span, E::Result)), "used".into()),
    );
    let bound = le(span, used, int(span, MAX_CHUNK_BYTES));
    let output = wrapper(REPORT_WRAPPER, report, requires, vec![bound.clone()]);
    let mut transformed = source.clone();
    // As with the existing fold invariant obligations, prove the generated
    // extent on the actual formatter first; the modular wrapper then
    // obtains it from the proved callee contract, never as an assumption.
    let declaration = transformed
        .functions
        .iter_mut()
        .find(|f| f.name == REPORT)
        .ok_or_else(|| fail("missing actual formatter for extent proof"))?;
    declaration.ensures.push(bound);
    transformed.functions.push(output);
    // Original declarations were lowered BEFORE insertion by lower_standalone.
    // Reuse ordinary call checking; no new MIR operation or proof rule.
    let projection = lower(&transformed)?;
    if projection.functions.len() != transformed.functions.len()
        || projection.functions.iter().any(|f| !f.total || !f.verified)
    {
        return Err(fail(
            "file fold report projection did not preserve all declarations",
        ));
    }
    let index = |name| {
        let mut all = projection
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == name);
        let (i, _) = all
            .next()
            .ok_or_else(|| fail("missing lowered report declaration"))?;
        if all.next().is_some() {
            return Err(fail("ambiguous lowered report declaration"));
        }
        Ok(i)
    };
    let plan = PureFileFoldReport {
        report: index(REPORT_WRAPPER)?,
        original_report: index(REPORT)?,
        fold,
        projection,
    };
    plan.entry().map_err(|why| err(span, why))?;
    Ok(plan)
}
