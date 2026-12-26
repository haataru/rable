//! Pure deterministic source-module resolution. Files and offsets are
//! provided by the project loader; no filesystem access occurs in this pass.
use rable_syntax::{self as ast, Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet};

pub struct ModuleUnit {
    pub path: Vec<String>,
    pub file: ast::ModuleFile,
    pub offset: usize,
}

/// A source-discovered project module with pending method elaboration.
/// This type cannot enter the ordinary resolver as a ModuleUnit directly.
pub struct RawModuleUnit {
    pub path: Vec<String>,
    pub file: ast::RawProjectModule,
    pub offset: usize,
}

const PREFIX: &str = "__rable_module_";
const MONO_PREFIX: &str = "__rable_mono_";
const MAX_DEPTH: usize = 128;
const MAX_NODES: usize = 200_000;
const MAX_FILES: usize = 1024;

type R<T> = Result<T, Diagnostic>;

fn error(span: Span, msg: impl Into<String>) -> Diagnostic {
    Diagnostic {
        span,
        message: msg.into(),
    }
}

fn origin(offset: usize) -> Span {
    Span {
        start: offset,
        end: offset,
    }
}

fn shift(span: Span, offset: usize) -> R<Span> {
    if span.start > span.end {
        return Err(error(origin(offset), "invalid source span"));
    }
    let add = |n: usize| {
        n.checked_add(offset)
            .ok_or_else(|| error(origin(offset), "source span offset overflow"))
    };
    Ok(Span {
        start: add(span.start)?,
        end: add(span.end)?,
    })
}

fn user_name(name: &str, span: Span) -> R<()> {
    let mut bytes = name.bytes();
    if name.starts_with(PREFIX) || name.starts_with(MONO_PREFIX) {
        return Err(error(
            span,
            format!("identifier '{name}' uses a reserved compiler prefix"),
        ));
    }
    if !bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        || !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(error(span, format!("invalid source identifier '{name}'")));
    }
    Ok(())
}

fn symbol_name(path: &[String], name: &str) -> String {
    if path.is_empty() {
        return name.to_owned();
    }
    let mut out = PREFIX.to_owned();
    for component in path.iter().map(String::as_str).chain(std::iter::once(name)) {
        use std::fmt::Write;
        write!(&mut out, "{}_{component}_", component.len()).expect("write to string");
    }
    out.pop(); // no trailing separator
    out
}

// Constants have no external entry name. Even a root constant gets an
// internal identity distinct from every lexical source identifier, so
// importing it under an alias cannot accidentally capture a local with
// the original root declaration's spelling during constant substitution.
fn const_name(path: &[String], name: &str) -> String {
    let mut out = format!("{PREFIX}const_");
    for component in path.iter().map(String::as_str).chain(std::iter::once(name)) {
        use std::fmt::Write;
        write!(&mut out, "{}_{component}_", component.len()).expect("write to string");
    }
    out.pop();
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Function,
    Struct,
    Enum,
    Const,
    Trait,
}

#[derive(Clone)]
struct Symbol {
    name: String,
    kind: Kind,
    public: bool,
}
type Namespace = BTreeMap<String, Symbol>;
type Catalog = BTreeMap<Vec<String>, Namespace>;

fn collect(unit: &ModuleUnit, traits: &[ast::TraitDecl]) -> R<(Namespace, BTreeSet<String>)> {
    let mut local = Namespace::new();
    let mut module_names = BTreeSet::new();
    for module in &unit.file.modules {
        let span = shift(module.span, unit.offset)?;
        user_name(&module.name, span)?;
        if !module_names.insert(module.name.clone()) {
            return Err(error(
                span,
                format!("duplicate child module '{}'", module.name),
            ));
        }
    }
    let p = &unit.file.program;
    let items = p
        .functions
        .iter()
        .map(|f| (&f.name, f.span, Kind::Function))
        .chain(p.structs.iter().map(|s| (&s.name, s.span, Kind::Struct)))
        .chain(p.enums.iter().map(|e| (&e.name, e.span, Kind::Enum)))
        .chain(p.constants.iter().map(|c| (&c.name, c.span, Kind::Const)))
        .chain(traits.iter().map(|t| (&t.name, t.span, Kind::Trait)));
    for (name, span, kind) in items {
        let span = shift(span, unit.offset)?;
        user_name(name, span)?;
        if module_names.contains(name) || local.contains_key(name) {
            return Err(error(
                span,
                format!("duplicate or conflicting declaration '{name}'"),
            ));
        }
        local.insert(
            name.clone(),
            Symbol {
                name: if kind == Kind::Const {
                    const_name(&unit.path, name)
                } else {
                    symbol_name(&unit.path, name)
                },
                kind,
                public: unit.file.public.contains(name),
            },
        );
    }
    for name in &unit.file.public {
        user_name(name, origin(unit.offset))?;
        if !local.contains_key(name) {
            return Err(error(
                origin(unit.offset),
                format!("public declaration '{name}' does not exist"),
            ));
        }
    }
    Ok((local, module_names))
}

fn imports(
    unit: &ModuleUnit,
    mut scope: Namespace,
    modules: &BTreeSet<String>,
    catalog: &Catalog,
) -> R<Namespace> {
    for import in &unit.file.imports {
        let span = shift(import.span, unit.offset)?;
        let Some((last, components)) = import.path.split_last() else {
            return Err(error(span, "empty import path"));
        };
        // Parser stores the path after its mandatory crate:: prefix.
        let path = components;
        for name in path.iter().chain(std::iter::once(last)) {
            user_name(name, span)?;
        }
        let alias = import.alias.as_ref().unwrap_or(last);
        user_name(alias, span)?;
        if modules.contains(alias) || scope.contains_key(alias) {
            return Err(error(
                span,
                format!("duplicate or conflicting import alias '{alias}'"),
            ));
        }
        let symbol = catalog
            .get(path)
            .and_then(|ns| ns.get(last))
            .ok_or_else(|| {
                error(
                    span,
                    format!("unknown imported symbol '{}'", import.path.join("::")),
                )
            })?;
        if path != unit.path && !symbol.public {
            return Err(error(
                span,
                format!("imported symbol '{}' is private", import.path.join("::")),
            ));
        }
        scope.insert(alias.clone(), symbol.clone());
    }
    Ok(scope)
}

struct PendingMethods {
    declarations: Vec<ast::ProjectMethod>,
    traits: ast::ProjectTraits,
    identifiers: BTreeMap<String, Span>,
}

/// Resolve raw project inputs, preserving pending method declarations and
/// calls until ordinary module rewriting has established nominal identities.
pub fn resolve_project_modules(units: Vec<RawModuleUnit>) -> Result<ast::Program, Vec<Diagnostic>> {
    resolve_project_modules_with(units, |_, _, _| Ok(()))
}

// A staged source profile may apply a private, checked transformation before
// canonical resolution. Ordinary resolution always uses the identity.
pub(crate) fn resolve_project_modules_with(
    units: Vec<RawModuleUnit>,
    mut prepare: impl FnMut(&[String], usize, &mut ast::RawProjectParts) -> Result<(), Vec<Diagnostic>>,
) -> Result<ast::Program, Vec<Diagnostic>> {
    if units.len() > MAX_FILES {
        return Err(vec![error(Span::default(), "module count limit exceeded")]);
    }
    let mut pending = BTreeMap::new();
    let units = units
        .into_iter()
        .map(|unit| {
            let mut parts = unit.file.into_parts();
            prepare(&unit.path, unit.offset, &mut parts)?;
            if parts.method_calls
                || !parts.methods.is_empty()
                || parts.traits.pending_span().is_some()
            {
                pending.insert(
                    unit.path.clone(),
                    PendingMethods {
                        declarations: parts.methods,
                        traits: parts.traits,
                        identifiers: parts.identifiers,
                    },
                );
            }
            // This temporary internal representation exists only inside the
            // method-aware resolver. The raw API exposes no incomplete Program.
            Ok(ModuleUnit {
                path: unit.path,
                offset: unit.offset,
                file: ast::ModuleFile {
                    program: ast::Program {
                        functions: parts.functions,
                        structs: parts.structs,
                        enums: parts.enums,
                        constants: parts.constants,
                        scalar_only_generic_functions: BTreeSet::new(),
                        trait_metadata: ast::TraitMetadata::default(),
                    },
                    modules: parts.modules,
                    imports: parts.imports,
                    public: parts.public,
                },
            })
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    resolve(&units, Some(&pending), false).map_err(|d| vec![d])
}

pub(crate) fn reserved_pure_byte_name(name: &str) -> bool {
    ["io_", "vec_", "string_", "file_", "proof_", "__rable_"]
        .iter()
        .any(|prefix| name.starts_with(prefix))
}

/// Resolve only the declared sources of the staged scalar byte-I/O profile.
/// The shared catalog, visibility and canonical rewriting are unchanged.
/// Only root main's body may retain the two existing byte-I/O intrinsic
/// calls; no ordinary resolver or other function receives that privilege.
pub(crate) fn resolve_pure_byte_io_modules(
    units: Vec<RawModuleUnit>,
) -> Result<ast::Program, Vec<Diagnostic>> {
    if units.len() > MAX_FILES {
        return Err(vec![error(Span::default(), "module count limit exceeded")]);
    }
    let mut plain = Vec::new();
    for unit in units {
        let span = origin(unit.offset);
        let parts = unit.file.into_parts();
        if parts.method_calls
            || !parts.methods.is_empty()
            || parts.traits.pending_span().is_some()
            || !parts.structs.is_empty()
            || !parts.enums.is_empty()
            || !parts.constants.is_empty()
        {
            return Err(vec![error(
                span,
                "pure byte I/O modules currently support only ordinary nongeneric function declarations",
            )]);
        }
        for f in &parts.functions {
            let at = shift(f.span, unit.offset).map_err(|d| vec![d])?;
            if f.is_generic() || reserved_pure_byte_name(&f.name) {
                return Err(vec![error(
                    at,
                    "generic or reserved function name in pure byte I/O modules",
                )]);
            }
            if unit.path.is_empty() && f.name == "main" {
                if f.effects != [ast::Effect::Io] {
                    return Err(vec![error(
                        at,
                        "pure byte I/O requires an Io-only root main",
                    )]);
                }
            } else if !f.effects.is_empty() || !f.total || !f.verified {
                return Err(vec![error(
                    at,
                    "every non-main function in pure byte I/O modules must be explicitly verified, total and pure",
                )]);
            }
        }
        for import in &parts.imports {
            let alias = import.alias.as_ref().or_else(|| import.path.last());
            if alias.is_some_and(|alias| reserved_pure_byte_name(alias)) {
                return Err(vec![error(
                    shift(import.span, unit.offset).map_err(|d| vec![d])?,
                    "reserved import alias in pure byte I/O modules",
                )]);
            }
        }
        for module in &parts.modules {
            if reserved_pure_byte_name(&module.name) {
                return Err(vec![error(
                    shift(module.span, unit.offset).map_err(|d| vec![d])?,
                    "reserved module name in pure byte I/O modules",
                )]);
            }
        }
        plain.push(ModuleUnit {
            path: unit.path,
            offset: unit.offset,
            file: ast::ModuleFile {
                program: ast::Program {
                    functions: parts.functions,
                    ..ast::Program::default()
                },
                modules: parts.modules,
                imports: parts.imports,
                public: parts.public,
            },
        });
    }
    resolve(&plain, None, true).map_err(|d| vec![d])
}
/// Resolve a complete explicit module tree into the existing flat-source
/// representation. Only declarations and their typed references are renamed;
/// locals, binders, field and variant names have their original semantics.
pub fn resolve_modules(units: &[ModuleUnit]) -> Result<ast::Program, Vec<Diagnostic>> {
    resolve(units, None, false).map_err(|d| vec![d])
}
fn resolve(
    units: &[ModuleUnit],
    pending: Option<&BTreeMap<Vec<String>, PendingMethods>>,
    pure_byte_io: bool,
) -> R<ast::Program> {
    if units.len() > MAX_FILES {
        return Err(error(Span::default(), "module count limit exceeded"));
    }
    let mut by_path = BTreeMap::new();
    let mut ordered = units.iter().collect::<Vec<_>>();
    ordered.sort_by(|a, b| (&a.path, a.offset).cmp(&(&b.path, b.offset)));
    for unit in ordered {
        let span = origin(unit.offset);
        if unit.path.len() > MAX_DEPTH {
            return Err(error(span, "module depth limit exceeded"));
        }
        for component in &unit.path {
            user_name(component, span)?;
        }
        if by_path.insert(unit.path.clone(), unit).is_some() {
            return Err(error(
                span,
                format!("duplicate module '{}'", unit.path.join("::")),
            ));
        }
    }
    if !by_path.contains_key(&Vec::new()) {
        return Err(error(Span::default(), "project has no root module"));
    }
    let mut catalog = Catalog::new();
    let mut children = BTreeMap::new();
    for (path, unit) in &by_path {
        let traits = pending
            .and_then(|table| table.get(path))
            .map_or(&[][..], |p| p.traits.declarations.as_slice());
        let (ns, modules) = collect(unit, traits)?;
        for decl in &unit.file.modules {
            let mut child = path.clone();
            child.push(decl.name.clone());
            if !by_path.contains_key(&child) {
                return Err(error(
                    shift(decl.span, unit.offset)?,
                    format!("missing child module '{}'", child.join("::")),
                ));
            }
        }
        catalog.insert(path.clone(), ns);
        children.insert(path.clone(), modules);
    }
    for (path, unit) in &by_path {
        if let Some((last, parent)) = path.split_last()
            && !children
                .get(parent)
                .is_some_and(|names| names.contains(last))
        {
            return Err(error(
                origin(unit.offset),
                format!("undeclared child module '{}'", path.join("::")),
            ));
        }
    }
    let mut out = ast::Program::default();
    let mut budget = MAX_NODES;
    let mut methods = Vec::new();
    let mut traits = Vec::new();
    let mut trait_impls = Vec::new();
    let mut trait_bounds = BTreeMap::new();
    let mut origins = BTreeMap::new();
    let methods_enabled = pending.is_some_and(|table| !table.is_empty());
    for (path, unit) in by_path {
        let scope = imports(unit, catalog[&path].clone(), &children[&path], &catalog)?;
        let mut rewrite = Rewrite {
            scope,
            offset: unit.offset,
            bound: BTreeMap::new(),
            const_bound: BTreeMap::new(),
            values: vec![],
            budget: &mut budget,
            preserve_methods: methods_enabled,
            allow_byte_stdio: false,
        };
        for c in &unit.file.program.constants {
            out.constants.push(rewrite.constant(c)?);
        }
        for f in &unit.file.program.functions {
            let function = if pure_byte_io && path.is_empty() && f.name == "main" {
                rewrite.function_named_with_stdio(f, None, true)?
            } else {
                rewrite.function(f)?
            };
            if let Some(bounds) = pending
                .and_then(|table| table.get(&path))
                .and_then(|local| local.traits.function_bounds.get(&f.name))
            {
                trait_bounds.insert(function.name.clone(), rewrite.trait_bounds(bounds)?);
            }
            if methods_enabled {
                origins.insert(function.name.clone(), path.clone());
            }
            out.functions.push(function);
        }
        if let Some(local) = pending.and_then(|table| table.get(&path)) {
            if let Some(f) = unit
                .file
                .program
                .functions
                .iter()
                .find(|f| !f.effects.is_empty())
            {
                return Err(error(
                    shift(f.span, unit.offset)?,
                    "value methods require an effect-free source file",
                ));
            }
            for decl in &local.traits.declarations {
                let span = rewrite.span(decl.span)?;
                rewrite.visit(0, span)?;
                let name = rewrite.lookup(&decl.name, &[Kind::Trait], span)?;
                let mut signatures = Vec::new();
                for m in &decl.methods {
                    let span = rewrite.span(m.span)?;
                    rewrite.visit(1, span)?;
                    let mut params = Vec::new();
                    for p in &m.params {
                        let span = rewrite.span(p.span)?;
                        rewrite.visit(2, span)?;
                        rewrite.visit(3, span)?;
                        // Signature Self is a placeholder, not a module lookup.
                        params.push(ast::Param {
                            name: rewrite.name(&p.name, span)?,
                            ty: p.ty.clone(),
                            mutable: p.mutable,
                            span,
                        });
                    }
                    rewrite.visit(2, span)?;
                    signatures.push(ast::TraitSignature {
                        name: rewrite.name(&m.name, span)?,
                        params,
                        ret: m.ret.clone(),
                        span,
                    });
                }
                traits.push(ast::TraitDecl {
                    name,
                    methods: signatures,
                    span,
                });
            }
            for imp in &local.traits.impls {
                let span = rewrite.span(imp.span)?;
                rewrite.visit(0, span)?;
                let Some(interface) = catalog[&path]
                    .get(&imp.interface)
                    .filter(|s| s.kind == Kind::Trait)
                else {
                    return Err(error(span, "impl requires a trait declared in this module"));
                };
                rewrite.bound.clear();
                rewrite.const_bound.clear();
                let implementer = rewrite.trait_implementer(&imp.implementer, span, 1)?;
                let token =
                    ast::implementer_token(&implementer).expect("checked trait implementer");
                let mut functions = Vec::new();
                for function in &imp.functions {
                    let fspan = rewrite.span(function.span)?;
                    let name = &function.name;
                    let local_symbol = format!(
                        "__rable_trait_method_{}_{}_{}_{}_{}_{}",
                        interface.name.len(),
                        interface.name,
                        token.len(),
                        token,
                        name.len(),
                        name
                    );
                    if let Some(collision) = local.identifiers.get(&local_symbol) {
                        return Err(error(
                            shift(*collision, unit.offset)?,
                            "source identifier collides with generated trait method symbol",
                        ));
                    }
                    let f = rewrite.function_named(function, Some(name))?;
                    rewrite.visit(1, fspan)?;
                    functions.push((f, symbol_name(&path, &local_symbol)));
                }
                trait_impls.push(ast::ResolvedTraitImpl {
                    interface: interface.name.clone(),
                    implementer,
                    functions,
                    owner: path.clone(),
                    span,
                });
            }
            for method in &local.declarations {
                let span = shift(method.function.span, unit.offset)?;
                // Lookup only the defining module's own declarations, never
                // its imported alias namespace. The exact canonical nominal
                // identity will become the method table key.
                let Some(receiver) = catalog[&path]
                    .get(&method.receiver)
                    .filter(|s| matches!(s.kind, Kind::Struct | Kind::Enum))
                else {
                    return Err(error(
                        span,
                        "impl requires a locally declared record or enum",
                    ));
                };
                if method.public && !receiver.public {
                    return Err(error(
                        span,
                        "public method requires a public record or enum",
                    ));
                }
                let local_symbol = method.local_symbol();
                if let Some(collision) = local.identifiers.get(&local_symbol) {
                    return Err(error(
                        shift(*collision, unit.offset)?,
                        "source identifier collides with generated method symbol",
                    ));
                }
                let function =
                    rewrite.function_named(&method.function, Some(&method.function.name))?;
                let symbol = symbol_name(&path, &local_symbol);
                if !method.bounds.is_empty() {
                    trait_bounds.insert(symbol.clone(), rewrite.trait_bounds(&method.bounds)?);
                }
                methods.push(ast::ResolvedMethod {
                    receiver: receiver.name.clone(),
                    owner_shape: method.owner_shape,
                    function,
                    symbol,
                    owner: path.clone(),
                    public: method.public,
                });
            }
        }
        for s in &unit.file.program.structs {
            out.structs.push(rewrite.structure(s)?);
        }
        for e in &unit.file.program.enums {
            out.enums.push(rewrite.enumeration(e)?);
        }
    }
    if methods_enabled {
        ast::elaborate_resolved_methods(out, methods, origins, traits, trait_impls, trait_bounds)
    } else {
        Ok(out)
    }
}

struct Rewrite<'a> {
    scope: Namespace,
    offset: usize,
    bound: BTreeMap<String, String>,
    const_bound: BTreeMap<String, String>,
    values: Vec<BTreeSet<String>>,
    budget: &'a mut usize,
    preserve_methods: bool,
    allow_byte_stdio: bool,
}
impl Rewrite<'_> {
    fn trait_bounds(&mut self, bounds: &[ast::TypeBound]) -> R<BTreeMap<String, String>> {
        let mut resolved = BTreeMap::new();
        for b in bounds {
            let span = self.span(b.span)?;
            self.visit(1, span)?;
            if self.bound.contains_key(&b.interface) || self.const_bound.contains_key(&b.interface)
            {
                return Err(error(span, "generic parameter cannot name a trait bound"));
            }
            let binder = self
                .bound
                .get(&b.parameter)
                .ok_or_else(|| error(span, "unknown bound parameter"))?;
            let interface = self.lookup(&b.interface, &[Kind::Trait], span)?;
            if resolved.insert(binder.clone(), interface).is_some() {
                return Err(error(span, "duplicate trait bound"));
            }
        }
        Ok(resolved)
    }
    fn visit(&mut self, depth: usize, span: Span) -> R<()> {
        if depth > MAX_DEPTH {
            return Err(error(span, "module AST depth limit exceeded"));
        }
        *self.budget = self
            .budget
            .checked_sub(1)
            .ok_or_else(|| error(span, "module AST node limit exceeded"))?;
        Ok(())
    }
    fn span(&self, span: Span) -> R<Span> {
        shift(span, self.offset)
    }
    fn name(&self, name: &str, span: Span) -> R<String> {
        user_name(name, span)?;
        Ok(name.to_owned())
    }
    fn value_binder(&self, name: &str, span: Span) -> R<String> {
        if self.const_bound.contains_key(name) {
            return Err(error(
                span,
                format!("value binder '{name}' shadows a const parameter"),
            ));
        }
        self.name(name, span)
    }
    fn reject_const_callee(&self, name: &str, span: Span) -> R<()> {
        let head = name.split("::").next().unwrap_or(name);
        if self.const_bound.contains_key(head) {
            return Err(error(
                span,
                format!("const parameter '{head}' is not a callable or nominal"),
            ));
        }
        Ok(())
    }
    fn lookup(&self, name: &str, kinds: &[Kind], span: Span) -> R<String> {
        user_name(name, span)?;
        let sym = self.scope.get(name).ok_or_else(|| {
            error(
                span,
                format!(
                    "unknown symbol '{name}' (declare it in this module or import it explicitly)"
                ),
            )
        })?;
        if !kinds.contains(&sym.kind) {
            return Err(error(
                span,
                format!("symbol '{name}' has the wrong declaration kind"),
            ));
        }
        Ok(sym.name.clone())
    }
    // Flat root nominal names can equal a generic binder's source spelling.
    // Rename binders before rewriting aliases so a root declaration reached
    // through an import can never become an accidental type substitution.
    // Child declaration encodings begin with a numeric length; this reserved
    // discriminator cannot collide with them or any user-written identifier.
    fn generic_names(&mut self, names: &[String], span: Span) -> R<Vec<String>> {
        self.bound.clear();
        self.const_bound.clear();
        let mut renamed = Vec::with_capacity(names.len());
        for (i, name) in names.iter().enumerate() {
            user_name(name, span)?;
            let binder = format!("{PREFIX}binder_{i}_{name}");
            if self.bound.insert(name.clone(), binder.clone()).is_some() {
                return Err(error(span, format!("duplicate type parameter '{name}'")));
            }
            renamed.push(binder);
        }
        Ok(renamed)
    }
    fn const_generic_names(&mut self, names: &[String], span: Span) -> R<Vec<String>> {
        let mut renamed = vec![];
        for (i, name) in names.iter().enumerate() {
            user_name(name, span)?;
            let binder = format!("{PREFIX}const_binder_{i}_{name}");
            if self.bound.contains_key(name)
                || self
                    .const_bound
                    .insert(name.clone(), binder.clone())
                    .is_some()
            {
                return Err(error(span, format!("duplicate generic parameter '{name}'")));
            }
            renamed.push(binder);
        }
        Ok(renamed)
    }
    fn constant_reference(&self, name: &str, span: Span) -> R<String> {
        if let Some(binder) = self.const_bound.get(name) {
            Ok(binder.clone())
        } else {
            self.lookup(name, &[Kind::Const], span)
        }
    }
    fn nominal(&self, name: &str, kind: Kind, span: Span) -> R<String> {
        self.reject_const_callee(name, span)?;
        if self.bound.contains_key(name) {
            return Err(error(
                span,
                format!(
                    "bound scalar type parameter '{name}' cannot name a nominal constructor or enum path"
                ),
            ));
        }
        self.lookup(name, &[kind], span)
    }
    fn trait_implementer(&mut self, t: &ast::Type, span: Span, depth: usize) -> R<ast::Type> {
        self.visit(depth, span)?;
        match t {
            ast::Type::Named(name, args) if args.is_empty() => Ok(ast::Type::Named(
                self.nominal(name, Kind::Struct, span)?,
                vec![],
            )),
            ast::Type::Named(..) => Err(error(
                span,
                "trait implementer requires scalar or nongeneric record",
            )),
            _ if ast::implementer_token(t).is_some() => Ok(t.clone()),
            _ => Err(error(
                span,
                "trait implementer requires scalar or nongeneric record",
            )),
        }
    }
    fn typ(&mut self, t: &ast::Type, span: Span, depth: usize) -> R<ast::Type> {
        self.visit(depth, span)?;
        use ast::Type as T;
        Ok(match t {
            T::Array(elem, n) => T::Array(Box::new(self.typ(elem, span, depth + 1)?), *n),
            T::ArrayConst(elem, name) => T::ArrayConst(
                Box::new(self.typ(elem, span, depth + 1)?),
                self.constant_reference(name, span)?,
            ),
            T::ConstArg(ast::ConstArgument::Name(name)) => T::ConstArg(ast::ConstArgument::Name(
                self.constant_reference(name, span)?,
            )),
            T::Slice(elem) => T::Slice(Box::new(self.typ(elem, span, depth + 1)?)),
            T::Ref { mutable, inner } => T::Ref {
                mutable: *mutable,
                inner: Box::new(self.typ(inner, span, depth + 1)?),
            },
            T::Named(n, args) => {
                self.reject_const_callee(n, span)?;
                let name = if let Some(binder) = self.bound.get(n) {
                    binder.clone()
                } else {
                    self.lookup(n, &[Kind::Struct, Kind::Enum], span)?
                };
                T::Named(name, self.types(args, span, depth + 1)?)
            }
            _ => t.clone(),
        })
    }
    fn types(&mut self, ts: &[ast::Type], span: Span, depth: usize) -> R<Vec<ast::Type>> {
        ts.iter().map(|t| self.typ(t, span, depth)).collect()
    }
    fn param(&mut self, p: &ast::Param) -> R<ast::Param> {
        let span = self.span(p.span)?;
        self.visit(0, span)?;
        Ok(ast::Param {
            name: self.name(&p.name, span)?,
            ty: self.typ(&p.ty, span, 1)?,
            mutable: p.mutable,
            span,
        })
    }
    fn constant(&mut self, c: &ast::ConstDecl) -> R<ast::ConstDecl> {
        let span = self.span(c.span)?;
        self.visit(0, span)?;
        self.bound.clear();
        self.const_bound.clear();
        self.values.clear();
        Ok(ast::ConstDecl {
            name: self.lookup(&c.name, &[Kind::Const], span)?,
            ty: self.typ(&c.ty, span, 1)?,
            value: self.expr(&c.value, 1)?,
            span,
        })
    }
    fn function(&mut self, f: &ast::Function) -> R<ast::Function> {
        self.function_named(f, None)
    }
    fn function_named(&mut self, f: &ast::Function, method_name: Option<&str>) -> R<ast::Function> {
        self.function_named_with_stdio(f, method_name, false)
    }
    fn function_named_with_stdio(
        &mut self,
        f: &ast::Function,
        method_name: Option<&str>,
        allow_stdio: bool,
    ) -> R<ast::Function> {
        let span = self.span(f.span)?;
        self.visit(0, span)?;
        let generics = self.generic_names(&f.generics, span)?;
        let const_generics = self.const_generic_names(&f.const_generics, span)?;
        self.values = vec![BTreeSet::new()];
        let params = f
            .params
            .iter()
            .map(|p| self.param(p))
            .collect::<R<Vec<_>>>()?;
        for p in &params {
            self.value_binder(&p.name, p.span)?;
            self.values[0].insert(p.name.clone());
        }
        let result = ast::Function {
            name: match method_name {
                Some(name) => self.name(name, span)?,
                None => self.lookup(&f.name, &[Kind::Function], span)?,
            },
            generics,
            const_generics,
            params,
            ret: self.typ(&f.ret, span, 1)?,
            total: f.total,
            verified: f.verified,
            effects: f.effects.clone(),
            requires: self.exprs(&f.requires, 1)?,
            ensures: self.exprs(&f.ensures, 1)?,
            decreases: f.decreases.as_ref().map(|e| self.expr(e, 1)).transpose()?,
            body: {
                self.allow_byte_stdio = allow_stdio;
                let body = self.scoped_stmts(&f.body, 1);
                self.allow_byte_stdio = false;
                body?
            },
            span,
        };
        self.values.clear();
        Ok(result)
    }
    fn structure(&mut self, s: &ast::StructDecl) -> R<ast::StructDecl> {
        let span = self.span(s.span)?;
        self.visit(0, span)?;
        let generics = self.generic_names(&s.generics, span)?;
        let const_generics = self.const_generic_names(&s.const_generics, span)?;
        Ok(ast::StructDecl {
            name: self.lookup(&s.name, &[Kind::Struct], span)?,
            generics,
            const_generics,
            fields: s.fields.iter().map(|p| self.param(p)).collect::<R<_>>()?,
            span,
        })
    }
    fn enumeration(&mut self, e: &ast::EnumDecl) -> R<ast::EnumDecl> {
        let span = self.span(e.span)?;
        self.visit(0, span)?;
        let generics = self.generic_names(&e.generics, span)?;
        Ok(ast::EnumDecl {
            name: self.lookup(&e.name, &[Kind::Enum], span)?,
            generics,
            variants: e
                .variants
                .iter()
                .map(|(n, ts)| Ok((self.name(n, span)?, self.types(ts, span, 1)?)))
                .collect::<R<_>>()?,
            span,
        })
    }
    fn exprs(&mut self, xs: &[ast::Expr], depth: usize) -> R<Vec<ast::Expr>> {
        xs.iter().map(|x| self.expr(x, depth)).collect()
    }
    fn expr(&mut self, e: &ast::Expr, depth: usize) -> R<ast::Expr> {
        use ast::ExprKind as E;
        let span = self.span(e.span)?;
        self.visit(depth, span)?;
        let d = depth + 1;
        let kind = match &e.kind {
            E::Int(n) => E::Int(*n),
            E::Bool(b) => E::Bool(*b),
            E::ConstValue { ty, value } => E::ConstValue {
                ty: self.typ(ty, span, d)?,
                value: *value,
            },
            E::Result => E::Result,
            E::Var(name) => {
                user_name(name, span)?;
                let bound = self.values.iter().rev().any(|scope| scope.contains(name));
                let resolved = if !bound {
                    self.const_bound.get(name).cloned().or_else(|| {
                        self.scope
                            .get(name)
                            .filter(|s| s.kind == Kind::Const)
                            .map(|s| s.name.clone())
                    })
                } else {
                    None
                };
                E::Var(resolved.unwrap_or_else(|| name.clone()))
            }
            E::Old(x) => E::Old(Box::new(self.expr(x, d)?)),
            E::Binary(op, l, r) => {
                E::Binary(*op, Box::new(self.expr(l, d)?), Box::new(self.expr(r, d)?))
            }
            E::Unary(op, x) => E::Unary(*op, Box::new(self.expr(x, d)?)),
            E::Index(base, index) => E::Index(
                Box::new(self.expr(base, d)?),
                Box::new(self.expr(index, d)?),
            ),
            E::RangeIndex { base, start, end } => E::RangeIndex {
                base: Box::new(self.expr(base, d)?),
                start: Box::new(self.expr(start, d)?),
                end: Box::new(self.expr(end, d)?),
            },
            E::Len(x) => E::Len(Box::new(self.expr(x, d)?)),
            E::Array(xs) => E::Array(self.exprs(xs, d)?),
            E::Call(name, args) => {
                self.reject_const_callee(name, span)?;
                let name = if self.allow_byte_stdio
                    && matches!(name.as_str(), "io_read_byte" | "io_write_byte")
                {
                    if self.scope.contains_key(name) {
                        return Err(error(
                            span,
                            "byte I/O intrinsic conflicts with a source declaration or alias",
                        ));
                    }
                    name.clone()
                } else if let Some((head, variant)) = name.split_once("::") {
                    format!(
                        "{}::{}",
                        self.nominal(head, Kind::Enum, span)?,
                        self.name(variant, span)?
                    )
                } else {
                    self.lookup(name, &[Kind::Function], span)?
                };
                E::Call(name, self.exprs(args, d)?)
            }
            E::GenericCall {
                name,
                type_args,
                args,
            } => {
                self.reject_const_callee(name, span)?;
                E::GenericCall {
                    name: self.lookup(name, &[Kind::Function], span)?,
                    type_args: self.types(type_args, span, d)?,
                    args: self.exprs(args, d)?,
                }
            }
            E::Cast { target, operand } => E::Cast {
                target: self.typ(target, span, d)?,
                operand: Box::new(self.expr(operand, d)?),
            },
            E::Record {
                name,
                type_args,
                fields,
            } => E::Record {
                name: self.nominal(name, Kind::Struct, span)?,
                type_args: self.types(type_args, span, d)?,
                fields: fields
                    .iter()
                    .map(|(n, x)| Ok((self.name(n, span)?, self.expr(x, d)?)))
                    .collect::<R<_>>()?,
            },
            E::TraitCall {
                implementer,
                interface,
                name,
                name_span,
                args,
            } => {
                if !self.preserve_methods {
                    return Err(error(span, "unelaborated trait call"));
                }
                let name_span = self.span(*name_span)?;
                self.reject_const_callee(interface, span)?;
                if self.bound.contains_key(interface) {
                    return Err(error(span, "type parameter cannot name a trait"));
                }
                E::TraitCall {
                    implementer: if let ast::Type::Named(n, args) = implementer
                        && args.is_empty()
                        && let Some(binder) = self.bound.get(n)
                    {
                        ast::Type::Named(binder.clone(), vec![])
                    } else {
                        self.trait_implementer(implementer, span, d)?
                    },
                    interface: self.lookup(interface, &[Kind::Trait], span)?,
                    name: self.name(name, name_span)?,
                    name_span,
                    args: self.exprs(args, d)?,
                }
            }
            E::MethodCall {
                receiver,
                name,
                name_span,
                type_args,
                args,
            } => {
                if !self.preserve_methods {
                    return Err(error(span, "unelaborated method call"));
                }
                let name_span = self.span(*name_span)?;
                E::MethodCall {
                    receiver: Box::new(self.expr(receiver, d)?),
                    name: self.name(name, name_span)?,
                    name_span,
                    type_args: self.types(type_args, span, d)?,
                    args: self.exprs(args, d)?,
                }
            }
            E::Field(base, name) => E::Field(Box::new(self.expr(base, d)?), self.name(name, span)?),
            E::EnumVariant {
                name,
                type_args,
                variant,
            } => E::EnumVariant {
                name: self.nominal(name, Kind::Enum, span)?,
                type_args: self.types(type_args, span, d)?,
                variant: self.name(variant, span)?,
            },
            E::EnumConstruct {
                name,
                type_args,
                variant,
                args,
            } => E::EnumConstruct {
                name: self.nominal(name, Kind::Enum, span)?,
                type_args: self.types(type_args, span, d)?,
                variant: self.name(variant, span)?,
                args: self.exprs(args, d)?,
            },
            E::IsVariant {
                value,
                enum_name,
                type_args,
                variant,
            } => E::IsVariant {
                value: Box::new(self.expr(value, d)?),
                enum_name: self.nominal(enum_name, Kind::Enum, span)?,
                type_args: self.types(type_args, span, d)?,
                variant: self.name(variant, span)?,
            },
            E::Payload {
                value,
                enum_name,
                type_args,
                variant,
                index,
            } => E::Payload {
                value: Box::new(self.expr(value, d)?),
                enum_name: self.nominal(enum_name, Kind::Enum, span)?,
                type_args: self.types(type_args, span, d)?,
                variant: self.name(variant, span)?,
                index: *index,
            },
            E::Borrow { mutable, expr } => E::Borrow {
                mutable: *mutable,
                expr: Box::new(self.expr(expr, d)?),
            },
            E::Deref(x) => E::Deref(Box::new(self.expr(x, d)?)),
            E::Quantifier {
                universal,
                name,
                ty,
                lower,
                upper,
                body,
            } => {
                let name = self.value_binder(name, span)?;
                let ty = self.typ(ty, span, d)?;
                let lower = Box::new(self.expr(lower, d)?);
                let upper = Box::new(self.expr(upper, d)?);
                self.values.push(BTreeSet::from([name.clone()]));
                let body = self.expr(body, d).map(Box::new);
                self.values.pop();
                E::Quantifier {
                    universal: *universal,
                    name,
                    ty,
                    lower,
                    upper,
                    body: body?,
                }
            }
        };
        Ok(ast::Expr { kind, span })
    }
    fn stmts(&mut self, xs: &[ast::Stmt], depth: usize) -> R<Vec<ast::Stmt>> {
        xs.iter().map(|s| self.stmt(s, depth)).collect()
    }
    fn scoped_stmts(&mut self, xs: &[ast::Stmt], depth: usize) -> R<Vec<ast::Stmt>> {
        self.values.push(BTreeSet::new());
        let result = self.stmts(xs, depth);
        self.values.pop();
        result
    }
    fn stmt(&mut self, s: &ast::Stmt, depth: usize) -> R<ast::Stmt> {
        use ast::StmtKind as S;
        let span = self.span(s.span)?;
        self.visit(depth, span)?;
        let d = depth + 1;
        let kind = match &s.kind {
            S::Block(body) => S::Block(self.scoped_stmts(body, d)?),
            S::Let {
                name,
                ty,
                mutable,
                value,
            } => {
                let name = self.value_binder(name, span)?;
                let ty = ty.as_ref().map(|t| self.typ(t, span, d)).transpose()?;
                let value = self.expr(value, d)?;
                self.values
                    .last_mut()
                    .expect("statement lexical scope")
                    .insert(name.clone());
                S::Let {
                    name,
                    ty,
                    mutable: *mutable,
                    value,
                }
            }
            S::Assign { target, value } => S::Assign {
                target: self.expr(target, d)?,
                value: self.expr(value, d)?,
            },
            S::If {
                condition,
                then_body,
                else_body,
            } => S::If {
                condition: self.expr(condition, d)?,
                then_body: self.scoped_stmts(then_body, d)?,
                else_body: self.scoped_stmts(else_body, d)?,
            },
            S::While {
                condition,
                invariants,
                decreases,
                body,
            } => S::While {
                condition: self.expr(condition, d)?,
                invariants: self.exprs(invariants, d)?,
                decreases: decreases.as_ref().map(|x| self.expr(x, d)).transpose()?,
                body: self.scoped_stmts(body, d)?,
            },
            S::ForRange {
                name,
                ty,
                start,
                end,
                invariants,
                body,
            } => {
                let name = self.value_binder(name, span)?;
                let ty = self.typ(ty, span, d)?;
                let start = self.expr(start, d)?;
                let end = self.expr(end, d)?;
                self.values.push(BTreeSet::from([name.clone()]));
                let invariants = self.exprs(invariants, d)?;
                let body = self.stmts(body, d)?;
                self.values.pop();
                S::ForRange {
                    name,
                    ty,
                    start,
                    end,
                    invariants,
                    body,
                }
            }
            S::Match { scrutinee, arms } => S::Match {
                scrutinee: self.expr(scrutinee, d)?,
                arms: arms.iter().map(|a| self.arm(a, d)).collect::<R<_>>()?,
            },
            S::Break => S::Break,
            S::Continue => S::Continue,
            S::Return(x) => S::Return(x.as_ref().map(|x| self.expr(x, d)).transpose()?),
            S::Assert(x) => S::Assert(self.expr(x, d)?),
            S::Expr(x) => S::Expr(self.expr(x, d)?),
        };
        Ok(ast::Stmt { kind, span })
    }
    fn arm(&mut self, a: &ast::MatchArm, depth: usize) -> R<ast::MatchArm> {
        let span = self.span(a.span)?;
        self.visit(depth, span)?;
        let enum_name = self.nominal(&a.enum_name, Kind::Enum, span)?;
        let variant = self.name(&a.variant, span)?;
        let bindings = a
            .bindings
            .iter()
            .map(|n| self.value_binder(n, span))
            .collect::<R<Vec<_>>>()?;
        self.values.push(bindings.iter().cloned().collect());
        let body = self.stmts(&a.body, depth + 1);
        self.values.pop();
        Ok(ast::MatchArm {
            enum_name,
            type_args: self.types(&a.type_args, span, depth + 1)?,
            variant,
            bindings,
            body: body?,
            span,
        })
    }
}
