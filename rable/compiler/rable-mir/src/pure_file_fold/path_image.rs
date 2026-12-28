//! Private source-owned whole-image projection; no native File or image admission.
use super::path_buffer::{lower_path_buffer_source, preserves_concrete};
use super::*;

const PACK: &str = "pack";
const EMIT: &str = "emit_word";
const PACK_WRAPPER: &str = "__rable_path_image_pack";
const EMIT_WRAPPER: &str = "__rable_path_image_emit";
pub const PATH_IMAGE_MAX_BYTES: usize = 312;
pub const PATH_IMAGE_WORDS: usize = PATH_IMAGE_MAX_BYTES / 8;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImage {
    original: ast::Program,
    project: Option<Vec<PathImageModuleSource>>,
    buffer: PathBuffer,
}

/// Exact UTF-8 module source. The complete bytes and logical path are kept
/// together, rather than a caller-supplied digest or pre-elaborated graph.
/// No filesystem path is opened by this model-only constructor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageModuleSource {
    pub path: Vec<String>,
    pub source: String,
}

pub struct PathImageEntries<'a> {
    pub compile: &'a Function,
    pub pack: &'a Function,
    pub emit: &'a Function,
}

impl PathImage {
    pub fn buffer(&self) -> &PathBuffer {
        &self.buffer
    }
    pub fn project_modules(&self) -> Option<&[PathImageModuleSource]> {
        self.project.as_deref()
    }
    pub fn projection(&self) -> &Program {
        self.buffer.projection()
    }
    pub fn checked_entries(&self) -> Result<PathImageEntries<'_>, String> {
        let rebuilt = match &self.project {
            Some(modules) => lower_path_image_project(modules),
            None => lower_path_image_standalone(&self.original),
        }
        .map_err(|why| format!("path image reconstruction: {why:?}"))?;
        if self != &rebuilt {
            return Err("path image differs from exact source reconstruction".into());
        }
        self.entries()
    }
    fn entries(&self) -> Result<PathImageEntries<'_>, String> {
        let get = |name| {
            self.projection()
                .functions
                .iter()
                .find(|f| f.name == name)
                .ok_or("missing exact image declaration")
        };
        let pack = get(PACK_WRAPPER)?;
        let emit = get(EMIT_WRAPPER)?;
        let code = Ty::Array(Box::new(Ty::U64), 4);
        let words = Ty::Array(Box::new(Ty::U16), 16);
        let Ty::Record { fields, .. } = &emit.ret else {
            return Err("emit_word must return nominal image word".into());
        };
        let shape = [("bits", Ty::U64), ("total", Ty::U64), ("error", Ty::U8)];
        if fields.len() != shape.len()
            || fields
                .iter()
                .zip(shape)
                .any(|((name, t), (expected, ty))| name != expected || *t != ty)
            || !signature(pack, &[&words], &code)
            || !signature(get(PACK)?, &[&words], &code)
            || !signature(emit, &[&code, &Ty::U64, &Ty::U64], &emit.ret)
            || !signature(get(EMIT)?, &[&code, &Ty::U64, &Ty::U64], &emit.ret)
        {
            return Err("invalid pack or emit_word image signature".into());
        }
        for (f, target) in [(pack, PACK), (emit, EMIT)] {
            let calls = f
                .blocks
                .iter()
                .flat_map(|b| &b.statements)
                .filter_map(|s| match s {
                    crate::Statement::Call { function, .. } => Some(function.as_str()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if calls != [target] {
                return Err("image wrapper must call exact source once".into());
            }
        }
        Ok(PathImageEntries {
            compile: self.buffer.checked_entry()?,
            pack,
            emit,
        })
    }
}

pub fn lower_path_image_standalone(source: &ast::Program) -> Result<PathImage, Vec<Diagnostic>> {
    lower_path_image_source(source, None)
}

/// Explicit private project entry. Parse and resolve the retained original
/// modules using ordinary project elaboration. Generic specialization is
/// performed by the existing lowerer before proof; runtime source bytes are
/// not among these module inputs and cannot specialize this graph.
pub fn lower_path_image_project(
    modules: &[PathImageModuleSource],
) -> Result<PathImage, Vec<Diagnostic>> {
    let fail = |m| err(Span::default(), m);
    if modules.is_empty() || modules.len() > 32 {
        return Err(fail(
            "path image project module count outside private bound",
        ));
    }
    let mut paths = BTreeSet::new();
    let mut offset = 0usize;
    let mut units = Vec::new();
    for m in modules {
        if m.source.len() > 262_144 || !paths.insert(m.path.clone()) {
            return Err(fail(
                "path image project repeated module or source outside private bound",
            ));
        }
        let file = ast::parse_project_module(&m.source)?;
        units.push(RawModuleUnit {
            path: m.path.clone(),
            file,
            offset,
        });
        offset = offset
            .checked_add(m.source.len())
            .and_then(|n| n.checked_add(1))
            .ok_or_else(|| fail("path image project source offset overflow"))?;
        if offset > 1_048_576 {
            return Err(fail(
                "path image project source total outside private bound",
            ));
        }
    }
    if !paths.contains(&Vec::<String>::new()) {
        return Err(fail("path image project requires exact root source"));
    }
    let source = crate::resolve_project_modules(units)?;
    lower_path_image_source(&source, Some(modules.to_vec()))
}

fn lower_path_image_source(
    source: &ast::Program,
    project: Option<Vec<PathImageModuleSource>>,
) -> Result<PathImage, Vec<Diagnostic>> {
    let span = Span::default();
    let fail = |m| err(span, m);
    if source
        .functions
        .iter()
        .any(|f| matches!(f.name.as_str(), PACK_WRAPPER | EMIT_WRAPPER))
    {
        return Err(fail("image source contains reserved wrapper"));
    }
    // Complete original source is checked BEFORE introducing either wrapper.
    lower_path_buffer_source(source, project.is_some())?;
    let before = if project.is_some() {
        Some(lower(source)?)
    } else {
        None
    };
    let select = |name| {
        let mut selected = source
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == name);
        let active = selected
            .next()
            .ok_or_else(|| fail("missing image declaration"))?;
        if selected.next().is_some() {
            return Err(fail("ambiguous image declaration"));
        }
        Ok(active)
    };
    let (_, pack) = select(PACK)?;
    let (emit_index, emit) = select(EMIT)?;
    let [_, used, index] = emit.params.as_slice() else {
        return Err(fail("emit_word requires three parameters"));
    };
    if !immutable_params(pack) || !immutable_params(emit) {
        return Err(fail("image parameters must be immutable"));
    }
    let field = |name: &str| expr(span, E::Field(Box::new(expr(span, E::Result)), name.into()));
    let binary = |op, a, b| expr(span, E::Binary(op, Box::new(a), Box::new(b)));
    let eq = |a, b| binary(BinOp::Eq, a, b);
    let extent = le(span, field("total"), int(span, PATH_IMAGE_MAX_BYTES as u64));
    let zero = eq(field("total"), int(span, 0));
    let bits_zero = eq(field("bits"), int(span, 0));
    let error_shape = binary(
        BinOp::Or,
        eq(field("error"), int(span, 0)),
        binary(BinOp::And, zero, bits_zero.clone()),
    );
    let inactive_zero = binary(
        BinOp::Or,
        binary(
            BinOp::Lt,
            var(span, &index.name),
            binary(BinOp::Shr, field("total"), int(span, 3)),
        ),
        bits_zero,
    );
    let ensures = vec![extent, error_shape, inactive_zero];
    let requirements = vec![
        le(
            span,
            var(span, &used.name),
            int(span, PATH_BUFFER_MAX_OUTPUT as u64),
        ),
        le(
            span,
            var(span, &index.name),
            int(span, (PATH_IMAGE_WORDS - 1) as u64),
        ),
    ];
    let pack_wrapper = wrapper(PACK_WRAPPER, pack, vec![], vec![]);
    let emit_wrapper = wrapper(EMIT_WRAPPER, emit, requirements, ensures.clone());
    let mut transformed = source.clone();
    transformed.functions[emit_index].ensures.extend(ensures);
    transformed.functions.extend([pack_wrapper, emit_wrapper]);
    let buffer = lower_path_buffer_source(&transformed, project.is_some())?;
    if let Some(before) = before
        && !preserves_concrete(
            &before,
            buffer.projection(),
            &["__rable_path_buffer_compile", PACK_WRAPPER, EMIT_WRAPPER],
            &[("compile", 1), (EMIT, 3)],
        )
    {
        return Err(fail("project path image changed original concrete graph"));
    }
    let image = PathImage {
        original: source.clone(),
        project,
        buffer,
    };
    image.entries().map_err(|why| err(span, why))?;
    Ok(image)
}
