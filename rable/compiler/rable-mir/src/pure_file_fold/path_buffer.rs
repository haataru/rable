//! Pure whole-input callback for a modeled path pair. No effectful source,
//! native ABI, filesystem access or executable admission.
use super::*;

const ENTRY: &str = "compile";
const WRAPPER: &str = "__rable_path_buffer_compile";
pub const PATH_BUFFER_MAX_INPUT: usize = 64;
pub const PATH_BUFFER_MAX_OUTPUT: usize = 32;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathBuffer {
    original: ast::Program,
    projection: Program,
    entry: usize,
    project: bool,
}

impl PathBuffer {
    pub fn projection(&self) -> &Program {
        &self.projection
    }

    pub fn checked_entry(&self) -> Result<&Function, String> {
        let rebuilt = lower_path_buffer_source(&self.original, self.project)
            .map_err(|why| format!("path buffer reconstruction: {why:?}"))?;
        if self != &rebuilt {
            return Err("path buffer differs from exact source reconstruction".into());
        }
        self.entry()
    }

    fn entry(&self) -> Result<&Function, String> {
        let wrapper = self
            .projection
            .functions
            .get(self.entry)
            .filter(|f| f.name == WRAPPER)
            .ok_or("missing exact path buffer wrapper")?;
        let original = self
            .projection
            .functions
            .iter()
            .find(|f| f.name == ENTRY)
            .ok_or("missing actual compile declaration")?;
        let Ty::Record { fields, .. } = &wrapper.ret else {
            return Err("path buffer result must be nominal record".into());
        };
        let shape = [
            ("words", Ty::Array(Box::new(Ty::U16), 16)),
            ("used", Ty::U64),
            ("error", Ty::U8),
        ];
        let input = Ty::Array(Box::new(Ty::U64), 8);
        if fields.len() != shape.len()
            || fields
                .iter()
                .zip(shape)
                .any(|((name, t), (expected, ty))| name != expected || *t != ty)
            || !signature(original, &[&input, &Ty::U64], &wrapper.ret)
            || !signature(wrapper, &[&input, &Ty::U64], &wrapper.ret)
        {
            return Err(
                "compile requires [u64;8], u64 and nominal {words:[u16;16], used:u64, error:u8}"
                    .into(),
            );
        }
        let calls = wrapper
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| match s {
                crate::Statement::Call { function, .. } => Some(function.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        if calls != [ENTRY] {
            return Err("path buffer wrapper must call actual compile once".into());
        }
        Ok(wrapper)
    }
}

/// Prove the actual callback over all eight packed words and used <= 64,
/// including arbitrary inactive suffixes. The transport supplies canonical
/// zero padding, but no source precondition on padding is assumed by proof.
/// Even a failing callback must respect the result extent; its proposed
/// bytes are never sent to transport on error.
pub fn lower_path_buffer_standalone(source: &ast::Program) -> Result<PathBuffer, Vec<Diagnostic>> {
    lower_path_buffer_source(source, false)
}

// Private project-only route. Generic definitions may be retained by the
// resolver without any concrete instance. Every actual concrete body is
// nevertheless required to be verified/total and bound to the exact source.
pub(super) fn project_ordinary_source(f: &ast::Function) -> bool {
    ordinary_source(f)
        || (f.is_generic()
            && f.total
            && f.effects.is_empty()
            && !matches!(f.name.as_str(), "main" | STEP_WRAPPER | FINISH_WRAPPER))
}

// Exact original concrete graph must be preserved. Only the specified
// additional postconditions and newly injected wrappers can differ.
pub(super) fn preserves_concrete(
    before: &Program,
    after: &Program,
    wrappers: &[&str],
    extra_ensures: &[(&str, usize)],
) -> bool {
    if after.functions.len() != before.functions.len() + wrappers.len()
        || wrappers
            .iter()
            .any(|name| before.functions.iter().any(|f| f.name == *name))
        || wrappers
            .iter()
            .any(|name| after.functions.iter().filter(|f| f.name == *name).count() != 1)
        || extra_ensures
            .iter()
            .any(|(name, _)| !before.functions.iter().any(|f| f.name == *name))
    {
        return false;
    }
    before.functions.iter().all(|f| {
        let mut found = after.functions.iter().filter(|g| g.name == f.name);
        let Some(g) = found.next() else {
            return false;
        };
        if found.next().is_some() {
            return false;
        }
        let extra = extra_ensures
            .iter()
            .find(|(name, _)| *name == f.name)
            .map(|(_, n)| *n)
            .unwrap_or(0);
        if g.ensures.len() != f.ensures.len() + extra {
            return false;
        }
        let mut normalized = g.clone();
        normalized.ensures.truncate(f.ensures.len());
        *f == normalized
    })
}

pub(super) fn lower_path_buffer_source(
    source: &ast::Program,
    project: bool,
) -> Result<PathBuffer, Vec<Diagnostic>> {
    let span = Span::default();
    let fail = |m| err(span, m);
    if source.functions.iter().any(|f| {
        !(if project {
            project_ordinary_source(f)
        } else {
            ordinary_source(f)
        }) || f.name == WRAPPER
    }) || (!project && !source.scalar_only_generic_functions.is_empty())
        || source.trait_metadata != ast::TraitMetadata::default()
    {
        return Err(fail(
            "path buffer requires ordinary verified total effect-free non-generic source",
        ));
    }
    let before = lower(source)?;
    if (!project && before.functions.len() != source.functions.len())
        || before.functions.iter().any(|f| !f.total || !f.verified)
    {
        return Err(fail(
            "path buffer must lower every original declaration before adding a wrapper",
        ));
    }
    let mut entries = source
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name == ENTRY);
    let (active, compile) = entries
        .next()
        .ok_or_else(|| fail("missing actual compile declaration"))?;
    if entries.next().is_some() {
        return Err(fail("ambiguous compile declaration"));
    }
    let [packed, used] = compile.params.as_slice() else {
        return Err(fail("compile requires exactly two input arguments"));
    };
    if packed.ty != Type::Array(Box::new(Type::U64), 8)
        || used.ty != Type::U64
        || !immutable_params(compile)
        || !matches!(&compile.ret, Type::Named(_,args) if args.is_empty())
    {
        return Err(fail("invalid compile input or result declaration"));
    }
    let extent = le(
        span,
        expr(
            span,
            E::Field(Box::new(expr(span, E::Result)), "used".into()),
        ),
        int(span, PATH_BUFFER_MAX_OUTPUT as u64),
    );
    let input_domain = le(
        span,
        var(span, &used.name),
        int(span, PATH_BUFFER_MAX_INPUT as u64),
    );
    let new_wrapper = wrapper(WRAPPER, compile, vec![input_domain], vec![extent.clone()]);
    let mut transformed = source.clone();
    transformed.functions[active].ensures.push(extent);
    transformed.functions.push(new_wrapper);
    let projection = lower(&transformed)?;
    if (!project && projection.functions.len() != transformed.functions.len())
        || projection.functions.iter().any(|f| !f.total || !f.verified)
    {
        return Err(fail(
            "path buffer projection must preserve all declarations",
        ));
    }
    if project && !preserves_concrete(&before, &projection, &[WRAPPER], &[(ENTRY, 1)]) {
        return Err(fail("project path buffer changed original concrete graph"));
    }
    let mut entries = projection
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name == WRAPPER);
    let (entry, _) = entries
        .next()
        .ok_or_else(|| fail("missing lowered compile wrapper"))?;
    if entries.next().is_some() {
        return Err(fail("ambiguous compile wrapper"));
    }
    let plan = PathBuffer {
        original: source.clone(),
        projection,
        entry,
        project,
    };
    plan.entry().map_err(|why| err(span, why))?;
    Ok(plan)
}
