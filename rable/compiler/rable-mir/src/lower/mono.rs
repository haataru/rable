//! Deterministic explicit specialization: scalar record parameters,
//! bounded owned arguments to functions and sums. This is
//! a source AST transformation only; every resulting nominal type and
//! executable operation is still checked by the existing concrete lowerer.
use super::*;
use ast::{ExprKind as E, StmtKind as S, Type};
use std::collections::VecDeque;

const PREFIX: &str = "__rable_mono_";
const MAX_INSTANCES: usize = 256;
const MAX_NOMINALS: usize = 1024;
const MAX_DEPTH: usize = 128;
const MAX_NODES: usize = 200_000;
const MAX_AGGREGATE_NAME_BYTES: usize = 4096;

/// Closed aggregate arguments are checked after concrete record DAG resolution.
/// Encoding is structural, not a hash. The enclosing specialization name
/// length-prefixes each argument token; distinct nominal names cannot collide
/// even if their type layouts coincide.
fn owned_arg_token(t: &Type, span: Span) -> R<String> {
    let token = if let Some(scalar) = scalar_token(t) {
        scalar.to_owned()
    } else {
        match t {
            Type::Named(name, args)
                if args.is_empty() && name.len() <= MAX_AGGREGATE_NAME_BYTES =>
            {
                format!("r{}_{}", name.len(), name)
            }
            Type::Array(elem, n) => {
                // An owned argument admits only one array layer; this is also
                // checked during resolution rather than trusting this encoding.
                if matches!(elem.as_ref(), Type::Array(..) | Type::ArrayConst(..)) {
                    return Err(error(span, "nested generic sum array argument"));
                }
                let element = owned_arg_token(elem, span)?;
                format!("a{n}_{}_{}", element.len(), element)
            }
            _ => {
                return Err(error(
                    span,
                    "invalid concrete generic sum argument identity",
                ));
            }
        }
    };
    if token.len() > MAX_AGGREGATE_NAME_BYTES {
        return Err(error(
            span,
            "generic aggregate argument name exceeds 4096 bytes",
        ));
    }
    Ok(token)
}

fn instance_name(kind: &str, name: &str, args: &[Type], span: Span) -> R<String> {
    if args.iter().all(|t| scalar_token(t).is_some()) {
        // Preserve historical scalar specialization identities exactly.
        let mut mangled = format!("{PREFIX}{kind}_{}_{name}", name.len());
        for arg in args {
            mangled.push('_');
            mangled.push_str(scalar_token(arg).expect("scalar argument"));
        }
        return Ok(mangled);
    }
    if name.len() > MAX_AGGREGATE_NAME_BYTES {
        return Err(error(span, "generic aggregate name exceeds 4096 bytes"));
    }
    let mut mangled = format!("{PREFIX}{kind}_agg_{}_{name}_{}", name.len(), args.len());
    for arg in args {
        let token = owned_arg_token(arg, span)?;
        mangled.push_str(&format!("_{}_{}", token.len(), token));
        if mangled.len() > MAX_AGGREGATE_NAME_BYTES {
            return Err(error(
                span,
                "generic aggregate instance name exceeds 4096 bytes",
            ));
        }
    }
    Ok(mangled)
}

/// A separate key family for bounded const-bearing functions. Exact owned
/// type tokens are length framed and normalized capacities are tagged in
/// declaration order. Type-only names keep the historical representation.
fn function_instance_name(
    name: &str,
    types: &[Type],
    capacities: &[usize],
    span: Span,
) -> R<String> {
    if capacities.is_empty() {
        return instance_name("fn", name, types, span);
    }
    if name.len() > MAX_AGGREGATE_NAME_BYTES {
        return Err(error(
            span,
            "generic function instance name exceeds 4096 bytes",
        ));
    }
    let mut mangled = format!(
        "{PREFIX}fn_const_{}_{name}_{}_{}",
        name.len(),
        types.len(),
        capacities.len()
    );
    for ty in types {
        let token = owned_arg_token(ty, span)?;
        mangled.push_str(&format!("_t{}_{}", token.len(), token));
    }
    for capacity in capacities {
        mangled.push_str(&format!("_c{capacity}"));
    }
    if mangled.len() > MAX_AGGREGATE_NAME_BYTES {
        return Err(error(
            span,
            "generic function instance name exceeds 4096 bytes",
        ));
    }
    Ok(mangled)
}

/// Sidecar closed type checks for concrete specialization arguments, including
/// phantom arguments that never appear in a payload. Not executable MIR.
pub(super) struct Concrete {
    pub program: ast::Program,
    pub record_arguments: Vec<(Type, Span)>,
    pub sum_arguments: Vec<(Type, Span)>,
    pub function_arguments: Vec<(Type, Span)>,
}

fn user_name(n: &str, span: Span) -> R<()> {
    if n.starts_with(PREFIX) {
        return Err(error(
            span,
            format!("identifier '{n}' uses reserved compiler prefix '{PREFIX}'"),
        ));
    }
    let mut bytes = n.bytes();
    if !bytes
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        || !bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return Err(error(span, format!("invalid source identifier '{n}'")));
    }
    Ok(())
}
fn path(n: &str, span: Span) -> R<()> {
    for component in n.split("::") {
        user_name(component, span)?;
    }
    Ok(())
}
fn scalar_token(t: &Type) -> Option<&'static str> {
    Some(match t {
        Type::I8 => "i8",
        Type::I16 => "i16",
        Type::I32 => "i32",
        Type::I64 => "i64",
        Type::U8 => "u8",
        Type::U16 => "u16",
        Type::U32 => "u32",
        Type::U64 => "u64",
        Type::Bool => "bool",
        _ => return None,
    })
}

struct FunctionInstance<'a> {
    template: &'a ast::Function,
    name: String,
    args: Vec<Type>,
    const_args: Vec<usize>,
}

/// Retain the checked source spelling alongside its canonical closed type.
/// Canonical names may contain the reserved monomorphization prefix; only the
/// source spelling can be passed through the ordinary explicit call resolver.
#[derive(Clone)]
struct TypeEvidence {
    source: Type,
    canonical: Type,
}

/// Tentative witnesses from one argument, discarded together if any part of
/// its structural pattern fails to match.
#[derive(Default)]
struct InferenceCandidates<'f> {
    types: Vec<(&'f str, TypeEvidence)>,
    capacities: Vec<(&'f str, usize)>,
}

impl TypeEvidence {
    fn scalar(ty: Type) -> Option<Self> {
        scalar_token(&ty).map(|_| Self {
            source: ty.clone(),
            canonical: ty,
        })
    }
}

struct Mono<'a> {
    templates: BTreeMap<&'a str, &'a ast::StructDecl>,
    names: BTreeSet<&'a str>,
    instances: BTreeMap<String, ast::StructDecl>,
    enum_instances: BTreeMap<String, ast::EnumDecl>,
    record_arguments: Vec<(Type, Span)>,
    sum_arguments: Vec<(Type, Span)>,
    function_arguments: Vec<(Type, Span)>,
    remaining: usize,
    sequence_profile: bool,
    sequence_owner_functions: bool,
    functions: BTreeMap<&'a str, &'a ast::Function>,
    scalar_only_generic_functions: &'a BTreeSet<String>,
    trait_metadata: &'a ast::TraitMetadata,
    active_template: String,
    structs: BTreeMap<&'a str, &'a ast::StructDecl>,
    enums: BTreeMap<&'a str, &'a ast::EnumDecl>,
    fn_instances: BTreeSet<String>,
    pending: VecDeque<FunctionInstance<'a>>,
    substitution: BTreeMap<String, Type>,
    const_substitution: BTreeMap<String, usize>,
    validation_only: bool,
    in_spec: bool,
    in_ensures: bool,
    loop_depth: usize,
    // Every binder is entered, even when its type is not known here.
    // Unknown inner binders must hide any outer evidence.
    scopes: Vec<BTreeMap<String, Option<TypeEvidence>>>,
    constants: constants::Constants,
}
impl<'a> Mono<'a> {
    fn visit(&mut self, depth: usize, span: Span) -> R<()> {
        if depth > MAX_DEPTH {
            return Err(error(span, "generic preprocessing depth limit"));
        }
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| error(span, "generic preprocessing node limit"))?;
        Ok(())
    }
    fn declare_name(&mut self, n: &'a str, span: Span) -> R<()> {
        self.visit(0, span)?;
        user_name(n, span)?;
        if !self.names.insert(n) {
            return Err(error(
                span,
                format!("duplicate or conflicting nominal name '{n}'"),
            ));
        }
        Ok(())
    }
    fn const_name(&self, n: &str, span: Span) -> R<()> {
        let head = n.split("::").next().unwrap_or(n);
        if self.const_substitution.contains_key(head) {
            return Err(error(
                span,
                format!("const parameter '{head}' is not a callable or nominal"),
            ));
        }
        Ok(())
    }
    fn const_place(&self, e: &ast::Expr) -> R<()> {
        if let E::Var(name) = &e.kind
            && self.const_substitution.contains_key(name)
        {
            return Err(error(
                e.span,
                format!("const parameter '{name}' is not an assignable or borrowable place"),
            ));
        }
        Ok(())
    }
    fn bind(&mut self, n: &str, span: Span) -> R<()> {
        if self.const_substitution.contains_key(n) {
            return Err(error(
                span,
                format!("value binder '{n}' shadows a const parameter"),
            ));
        }
        let inserted = self
            .scopes
            .last_mut()
            .expect("lexical scope")
            .insert(n.to_owned(), None);
        if self.validation_only && inserted.is_some() {
            return Err(error(span, format!("duplicate local '{n}' in this scope")));
        }
        Ok(())
    }
    fn is_copy_evidence(&self, canonical: &Type) -> bool {
        let leaf = |ty: &Type| {
            scalar_token(ty).is_some()
                || matches!(ty, Type::Named(name, args) if args.is_empty() &&
                    (self.structs.contains_key(name.as_str()) || self.instances.contains_key(name)))
        };
        leaf(canonical) || matches!(canonical, Type::Array(elem, _) if leaf(elem))
    }

    fn remembers_inference_evidence(&self) -> bool {
        !self.validation_only
            && !self.sequence_profile
            && !self.sequence_owner_functions
            && self.substitution.is_empty()
            && self.const_substitution.is_empty()
    }

    fn remember_type(&mut self, name: &str, source: &Type, canonical: &Type) {
        // Only ordinary non-generic callers consult this evidence. Admit the
        // shape, not the layout: the existing owned ABI checks the latter.
        if !self.remembers_inference_evidence() {
            return;
        }
        if self.is_copy_evidence(canonical) {
            *self
                .scopes
                .last_mut()
                .expect("lexical scope")
                .get_mut(name)
                .expect("bound local") = Some(TypeEvidence {
                source: source.clone(),
                canonical: canonical.clone(),
            });
        }
    }

    /// Syntactic evidence only. No expected result, default numeric width,
    /// conversion, or speculative specialization. The typed lowerer still
    /// checks every expression after this pass. Aggregates contribute only
    /// through a lexical variable whose type has exact evidence, its
    /// explicitly declared non-generic record fields, or fixed-array elements
    /// of such known values.
    fn type_evidence(&mut self, expr: &ast::Expr, depth: usize) -> R<Option<TypeEvidence>> {
        if let E::Var(name) = &expr.kind
            && let Some(local) = self.scopes.iter().rev().find_map(|s| s.get(name))
        {
            return Ok(local.clone());
        }
        if let E::Field(base, field) = &expr.kind {
            // Follow only known lexical Copy records. Charge each projection
            // to the same structural preprocessing budget. No inference from
            // a generated name, physical field layout, or arbitrary base.
            self.visit(depth, expr.span)?;
            let Some(parent) = self.type_evidence(base, depth + 1)? else {
                return Ok(None);
            };
            let Type::Named(name, args) = &parent.source else {
                return Ok(None);
            };
            if !args.is_empty() || parent.source != parent.canonical {
                return Ok(None);
            }
            let Some(decl) = self.structs.get(name.as_str()).copied() else {
                return Ok(None);
            };
            if !decl.generics.is_empty() || !decl.const_generics.is_empty() {
                return Ok(None);
            }
            let mut fields = decl.fields.iter().filter(|f| f.name == *field);
            let Some(selected) = fields.next() else {
                return Ok(None);
            };
            if fields.next().is_some() {
                return Ok(None);
            }
            // Use the declaration's source type, whose nominal references
            // and named capacities have already been resolved. The typed
            // lowerer still checks the real field access and value copy.
            let canonical = self.ty(&selected.ty, selected.span, depth + 1)?;
            return Ok(self.is_copy_evidence(&canonical).then(|| TypeEvidence {
                source: selected.ty.clone(),
                canonical,
            }));
        }
        if let E::Index(base, _) = &expr.kind {
            // Every element of a known fixed Copy array has its declared
            // element type. Index evidence does not evaluate the index,
            // assume a bound, infer a length, or inspect a temporary base.
            // The ordinary lowerer still checks the exact indexed access.
            self.visit(depth, expr.span)?;
            let Some(parent) = self.type_evidence(base, depth + 1)? else {
                return Ok(None);
            };
            let (Type::Array(source, _) | Type::ArrayConst(source, _), Type::Array(canonical, _)) =
                (parent.source, parent.canonical)
            else {
                return Ok(None);
            };
            return Ok(self.is_copy_evidence(&canonical).then_some(TypeEvidence {
                source: *source,
                canonical: *canonical,
            }));
        }
        Ok(
            ast::direct_scalar_evidence(expr, |name| {
                self.constants.get(name).map(|v| v.ty.clone())
            })
            .and_then(TypeEvidence::scalar),
        )
    }

    /// Recover exact evidence from a narrow, already elaborated initializer.
    /// No type is added to the let statement: the ordinary typed lowerer
    /// must still infer the initializer's type and check its actual value.
    /// Collect before entering the new binding so `let x = x` uses the
    /// previous scope, not the newly shadowing name.
    fn initializer_evidence(
        &mut self,
        source: &ast::Expr,
        normalized: &ast::Expr,
        depth: usize,
    ) -> R<Option<TypeEvidence>> {
        if !self.remembers_inference_evidence() {
            return Ok(None);
        }
        if let Some(ty) = self.type_evidence(source, depth)? {
            return Ok(Some(ty));
        }
        if let (
            E::Record {
                name, type_args, ..
            },
            E::Record {
                name: concrete,
                type_args: closed,
                ..
            },
        ) = (&source.kind, &normalized.kind)
            && closed.is_empty()
        {
            // The constructor itself was resolved by self.expr, including
            // canonical specialization. Retain the source type spelling for
            // the existing explicit generic_call resolver; never turn a
            // compiler-reserved generated name into source.
            let canonical = Type::Named(concrete.clone(), vec![]);
            if self.is_copy_evidence(&canonical) {
                return Ok(Some(TypeEvidence {
                    source: Type::Named(name.clone(), type_args.clone()),
                    canonical,
                }));
            }
        }
        // The resolver has already identified this ordinary callee in its
        // defining module. Its declared result is independent of both its
        // arguments and the context in which this binding will be used.
        // Never reconstruct source types from generated specialization names.
        if let (E::Call(name, _), E::Call(target, _)) = (&source.kind, &normalized.kind)
            && name == target
            && let Some(&callee) = self.functions.get(name.as_str())
            && !callee.is_generic()
            && callee.effects.is_empty()
        {
            let canonical = self.ty(&callee.ret, callee.span, depth)?;
            if self.is_copy_evidence(&canonical) {
                return Ok(Some(TypeEvidence {
                    source: callee.ret.clone(),
                    canonical,
                }));
            }
        }
        Ok(None)
    }

    /// Match an already-typed closed Copy shape against its formal pattern.
    /// The caller accumulates witnesses only if the *entire* argument shape
    /// matches. Recursion visits source types under the existing depth and
    /// node budget. No inference from physical layouts or mangled names.
    fn structural_evidence<'f>(
        &mut self,
        f: &'f ast::Function,
        formal: &'f Type,
        actual: (&Type, &Type),
        span: Span,
        depth: usize,
        evidence: &mut InferenceCandidates<'f>,
    ) -> R<bool> {
        self.visit(depth, span)?;
        let (source, canonical) = actual;
        if !self.is_copy_evidence(canonical) {
            return Ok(false);
        }
        if let Type::Named(name, children) = formal
            && children.is_empty()
            && f.generics.contains(name)
        {
            evidence.types.push((
                name,
                TypeEvidence {
                    source: source.clone(),
                    canonical: canonical.clone(),
                },
            ));
            return Ok(true);
        }
        if scalar_token(formal).is_some() {
            return Ok(formal == canonical);
        }
        if let Type::Array(elem, length) = formal {
            if let Type::Array(canonical_element, actual_length) = canonical
                && length == actual_length
                && let Type::Array(source_element, _) | Type::ArrayConst(source_element, _) = source
            {
                return self.structural_evidence(
                    f,
                    elem,
                    (source_element, canonical_element),
                    span,
                    depth + 1,
                    evidence,
                );
            }
            return Ok(false);
        }
        let Type::Named(formal_name, formal_args) = formal else {
            return Ok(false);
        };
        let Type::Named(actual_name, actual_args) = source else {
            return Ok(false);
        };
        let Some(decl) = self.structs.get(formal_name.as_str()) else {
            return Ok(false);
        };
        let types = decl.generics.len();
        let consts = decl.const_generics.len();
        if formal_name != actual_name
            || formal_args.len() != actual_args.len()
            || formal_args.len() != types + consts
        {
            return Ok(false);
        }
        if formal_args.is_empty() {
            return Ok(formal == canonical);
        }
        // The enclosing annotation was already normalized. Resolve the
        // source child spelling exactly as the explicit type arguments would
        // be resolved; its nominal identity may itself be parameterized.
        for (expected, source_child) in formal_args[..types].iter().zip(&actual_args[..types]) {
            let canonical_child = self.ty(source_child, span, depth + 1)?;
            if !self.structural_evidence(
                f,
                expected,
                (source_child, &canonical_child),
                span,
                depth + 1,
                evidence,
            )? {
                return Ok(false);
            }
        }
        // The declaration determines which arguments are capacities. Match
        // these against the exact closed const arguments, not fields, sizes,
        // or a decoded specialization name. Formal consts that are not
        // binders must agree too, including named module constants.
        for (expected, source_child) in formal_args[types..].iter().zip(&actual_args[types..]) {
            let capacity = self.bounded_const_arg(source_child, span, depth + 1)?;
            if let Type::ConstArg(ast::ConstArgument::Name(binder)) = expected
                && f.const_generics.contains(binder)
            {
                self.visit(depth + 1, span)?;
                evidence.capacities.push((binder, capacity));
            } else if self.bounded_const_arg(expected, span, depth + 1)? != capacity {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn inferred_call(
        &mut self,
        f: &ast::Function,
        args: &[ast::Expr],
        span: Span,
        depth: usize,
    ) -> R<String> {
        let explicit = || {
            error(
                span,
                format!(
                    "generic function '{}' requires explicit type arguments",
                    f.name
                ),
            )
        };
        if self.validation_only
            || self.sequence_profile
            || self.sequence_owner_functions
            || !self.substitution.is_empty()
            || !self.const_substitution.is_empty()
            || !f.effects.is_empty()
            || self.scalar_only_generic_functions.contains(&f.name)
            || self
                .functions
                .get(self.active_template.as_str())
                .is_some_and(|caller| !caller.effects.is_empty())
        {
            return Err(explicit());
        }
        if self.in_spec {
            return Err(error(
                span,
                "calls are not supported in pure specifications",
            ));
        }
        if args.len() != f.params.len() {
            return Err(error(
                span,
                format!(
                    "generic function '{}' expects {} arguments, found {}",
                    f.name,
                    f.params.len(),
                    args.len()
                ),
            ));
        }
        let mut evidence = BTreeMap::new();
        let mut capacities = BTreeMap::new();
        for (param, arg) in f.params.iter().zip(args) {
            self.visit(depth + 1, arg.span)?;
            if let Some(ty) = self.type_evidence(arg, depth + 1)? {
                let mut candidates = InferenceCandidates::default();
                // A top-level fixed array supplies its canonical length to
                // a declared const binder. The element must match the entire
                // formal shape before *either* kind of witness is retained.
                if let Type::ArrayConst(element, binder) = &param.ty
                    && f.const_generics.contains(binder)
                {
                    self.visit(depth + 1, arg.span)?;
                    let (
                        Type::Array(canonical_element, length),
                        Type::Array(source_element, _) | Type::ArrayConst(source_element, _),
                    ) = (&ty.canonical, &ty.source)
                    else {
                        continue;
                    };
                    if !self.structural_evidence(
                        f,
                        element,
                        (source_element, canonical_element),
                        arg.span,
                        depth + 2,
                        &mut candidates,
                    )? {
                        continue;
                    }
                    candidates.capacities.push((binder, *length));
                } else if !self.structural_evidence(
                    f,
                    &param.ty,
                    (&ty.source, &ty.canonical),
                    arg.span,
                    depth + 1,
                    &mut candidates,
                )? {
                    continue;
                }
                for (binder, length) in candidates.capacities {
                    if let Some(previous) = capacities.insert(binder, length)
                        && previous != length
                    {
                        return Err(error(
                            arg.span,
                            format!(
                                "conflicting capacity evidence for '{binder}'; supply explicit const arguments"
                            ),
                        ));
                    }
                }
                for (binder, ty) in candidates.types {
                    match evidence.entry(binder) {
                        std::collections::btree_map::Entry::Vacant(slot) => {
                            slot.insert(ty);
                        }
                        std::collections::btree_map::Entry::Occupied(slot) => {
                            let previous: &TypeEvidence = slot.get();
                            if previous.canonical != ty.canonical {
                                return Err(error(
                                    arg.span,
                                    format!(
                                        "conflicting type evidence for '{binder}'; supply explicit type arguments"
                                    ),
                                ));
                            }
                        }
                    }
                }
            }
        }
        let mut concrete = Vec::with_capacity(f.generics.len() + f.const_generics.len());
        for binder in &f.generics {
            let ty = evidence.get(binder.as_str()).ok_or_else(|| {
                error(
                    span,
                    format!(
                        "cannot infer type parameter '{binder}'; generic function '{}' requires explicit type arguments",
                        f.name
                    ),
                )
            })?;
            // Resolve the original source spelling through explicit generic
            // call machinery, including trait checks and the ABI sidecar.
            concrete.push(ty.source.clone());
        }
        for binder in &f.const_generics {
            let capacity = capacities.get(binder.as_str()).ok_or_else(|| {
                error(
                    span,
                    format!(
                        "cannot infer const parameter '{binder}'; generic function '{}' requires explicit const arguments",
                        f.name
                    ),
                )
            })?;
            let value = u64::try_from(*capacity)
                .map_err(|_| error(span, "inferred capacity cannot be represented as u64"))?;
            // Use an ordinary const literal so the existing specialization
            // resolver enforces the same capacity and layout limits.
            concrete.push(Type::ConstArg(ast::ConstArgument::Literal(value)));
        }
        self.generic_call(&f.name, &concrete, args.len(), span, depth)
    }

    fn array_capacity(&self, name: &str, span: Span) -> R<usize> {
        if let Some(value) = self.const_substitution.get(name) {
            return Ok(*value);
        }
        array_capacity(&self.constants, name, span)
    }

    fn bounded_const_arg(&mut self, argument: &Type, span: Span, depth: usize) -> R<usize> {
        self.visit(depth, span)?;
        resolve_const_argument(argument, span, |name| self.array_capacity(name, span))
    }

    /// Instantiate a validated scalar/owned record leaf using declaration
    /// bindings, never the caller's lexical type substitution.
    fn record_template_leaf(
        &mut self,
        t: &Type,
        mapping: &BTreeMap<&str, &Type>,
        capacities: &BTreeMap<&str, usize>,
        span: Span,
        depth: usize,
    ) -> R<Type> {
        self.visit(depth, span)?;
        if scalar_token(t).is_some() {
            return Ok(t.clone());
        }
        let Type::Named(name, args) = t else {
            return Err(error(span, "invalid owned const-generic record field"));
        };
        if let Some(bound) = mapping.get(name.as_str()) {
            if args.is_empty() {
                return Ok((*bound).clone());
            }
            return Err(error(
                span,
                "bound type parameter cannot take type arguments",
            ));
        }
        let child = self
            .structs
            .get(name.as_str())
            .copied()
            .ok_or_else(|| error(span, "unknown concrete owned record field"))?;
        let types = child.generics.len();
        let consts = child.const_generics.len();
        if args.len() != types + consts {
            return Err(error(
                span,
                "record child requires exact type and const argument count",
            ));
        }
        let mut type_args = Vec::with_capacity(types);
        for arg in &args[..types] {
            self.visit(depth + 1, span)?;
            let concrete = if scalar_token(arg).is_some() {
                arg.clone()
            } else if let Type::Named(param, a) = arg
                && a.is_empty()
                && let Some(bound) = mapping.get(param.as_str())
            {
                (*bound).clone()
            } else {
                return Err(error(span, "record child requires scalar type arguments"));
            };
            type_args.push(concrete);
        }
        let const_args = args[types..]
            .iter()
            .map(|arg| {
                self.visit(depth + 1, span)?;
                resolve_const_argument(arg, span, |name| {
                    // These names belong to the enclosing record declaration,
                    // never the caller's generic function substitutions.
                    capacities
                        .get(name)
                        .copied()
                        .map_or_else(|| array_capacity(&self.constants, name, span), Ok)
                })
            })
            .collect::<R<Vec<_>>>()?;
        let result = if types == 0 && consts == 0 {
            name.clone()
        } else {
            self.record_instance(child, &type_args, &const_args, span, depth + 1)?
        };
        Ok(Type::Named(result, vec![]))
    }

    fn record_template_field(
        &mut self,
        t: &Type,
        mapping: &BTreeMap<&str, &Type>,
        capacities: &BTreeMap<&str, usize>,
        span: Span,
        depth: usize,
    ) -> R<Type> {
        self.visit(depth, span)?;
        match t {
            Type::Array(elem, n) => Ok(Type::Array(
                Box::new(self.record_template_leaf(elem, mapping, capacities, span, depth + 1)?),
                bounded_capacity(*n, span)?,
            )),
            Type::ArrayConst(elem, name) => {
                let n = if let Some(n) = capacities.get(name.as_str()) {
                    *n
                } else {
                    // A record declaration resolves its own constants; do not
                    // capture a similarly named binder of the caller function.
                    array_capacity(&self.constants, name, span)?
                };
                Ok(Type::Array(
                    Box::new(self.record_template_leaf(
                        elem,
                        mapping,
                        capacities,
                        span,
                        depth + 1,
                    )?),
                    bounded_capacity(n, span)?,
                ))
            }
            _ => self.record_template_leaf(t, mapping, capacities, span, depth + 1),
        }
    }

    /// Resolve bounded owned nominal arguments. Only a direct sum argument
    /// in the ordinary profile may introduce a nested payload-bearing sum.
    /// Record arguments and array elements retain their existing restrictions.
    fn sum_arg(
        &mut self,
        t: &Type,
        span: Span,
        depth: usize,
        allow_array: bool,
        allow_nested_sum: bool,
    ) -> R<Type> {
        self.visit(depth, span)?;
        if scalar_token(t).is_some() {
            return Ok(t.clone());
        }
        if let Type::Named(name, args) = t {
            user_name(name, span)?;
            if let Some(bound) = self.substitution.get(name) {
                // A forwarded closed argument still passes the independent payload-layout check.
                if args.is_empty() && (allow_array || !matches!(bound, Type::Array(..))) {
                    return Ok(bound.clone());
                }
            } else if let Some(template) = self.enums.get(name.as_str()) {
                // Unit-only enums and indirect sums remain outside the owned
                // payload profile. The closed catalog checks every argument
                // again, including a type forwarded from a generic caller.
                if allow_nested_sum
                    && !self.sequence_profile
                    && template
                        .variants
                        .iter()
                        .any(|(_, fields)| !fields.is_empty())
                {
                    return Ok(Type::Named(
                        self.enum_name(name, args, span, depth + 1)?,
                        vec![],
                    ));
                }
                return Err(error(
                    span,
                    "generic sum arguments cannot contain another enum in the bounded Copy layout unless it is a direct payload-bearing sum in the ordinary profile",
                ));
            } else if self.structs.contains_key(name.as_str()) {
                if name.len() > MAX_AGGREGATE_NAME_BYTES {
                    return Err(error(
                        span,
                        "generic aggregate argument name exceeds 4096 bytes",
                    ));
                }
                let concrete = self.named(name, args, span, false, depth + 1)?;
                return Ok(Type::Named(concrete, vec![]));
            }
        }
        if allow_array {
            let array = match t {
                Type::Array(elem, n) => Some((elem, *n)),
                Type::ArrayConst(elem, name) => Some((elem, self.array_capacity(name, span)?)),
                _ => None,
            };
            if let Some((elem, n)) = array {
                if n > MAX_RECORD_ARRAY_ELEMENTS {
                    return Err(error(span, "generic sum array argument length exceeds 32"));
                }
                return Ok(Type::Array(
                    Box::new(self.sum_arg(elem, span, depth + 1, false, false)?),
                    n,
                ));
            }
        }
        Err(error(
            span,
            "generic sum arguments must be concrete scalar integer or bool, exact bound scalar parameters, owned records or bounded one-dimensional arrays of these types",
        ))
    }

    fn generic_call(
        &mut self,
        name: &str,
        args: &[Type],
        value_count: usize,
        span: Span,
        depth: usize,
    ) -> R<String> {
        user_name(name, span)?;
        self.const_name(name, span)?;
        if self.in_spec {
            return Err(error(
                span,
                "calls are not supported in pure specifications",
            ));
        }
        let f = self
            .functions
            .get(name)
            .copied()
            .ok_or_else(|| error(span, format!("unknown generic function '{name}'")))?;
        if !f.is_generic() {
            return Err(error(
                span,
                format!("non-generic function '{name}' does not accept type arguments"),
            ));
        }
        let type_count = f.generics.len();
        let const_count = f.const_generics.len();
        if args.len() != type_count + const_count {
            // Keep existing type-only diagnostics stable.
            let expected = if const_count == 0 {
                format!("{type_count} explicit type arguments")
            } else {
                format!("{type_count} explicit type and {const_count} const arguments")
            };
            return Err(error(
                span,
                format!(
                    "generic function '{name}' requires {expected}, found {}",
                    args.len()
                ),
            ));
        }
        if value_count != f.params.len() {
            return Err(error(
                span,
                format!(
                    "generic function '{name}' expects {} arguments, found {value_count}",
                    f.params.len()
                ),
            ));
        }
        let mut concrete = Vec::with_capacity(type_count);
        for (parameter, arg) in f.generics.iter().zip(&args[..type_count]) {
            let bound = self.trait_metadata.bound(name, parameter);
            // During unused-template validation, inspect original source
            // arguments. Dummy i64 substitutions have no trait membership.
            if let Some(interface) = bound
                && self.validation_only
            {
                if let Type::Named(binder, params) = arg
                    && params.is_empty()
                    && self.substitution.contains_key(binder)
                {
                    if self.trait_metadata.bound(&self.active_template, binder) != Some(interface) {
                        return Err(error(
                            span,
                            "forwarded type parameter requires the same declared trait bound",
                        ));
                    }
                } else if !self.trait_metadata.has_implementation(interface, arg) {
                    return Err(error(
                        span,
                        "concrete type does not implement required trait bound",
                    ));
                }
            }
            let t = self.ty(arg, span, depth + 1)?;
            if let Some(interface) = bound
                && !self.validation_only
                && !self.trait_metadata.has_implementation(interface, &t)
            {
                return Err(error(
                    span,
                    "concrete type does not implement required trait bound",
                ));
            }
            // A method receiver may forward a caller's type binder. Check
            // the substituted type, including phantom arguments, before
            // reserving any instance. Ordinary generic calls retain their
            // bounded owned argument domain.
            if self.scalar_only_generic_functions.contains(name) && scalar_token(&t).is_none() {
                return Err(error(
                    span,
                    "generic method specialization requires scalar type arguments",
                ));
            }
            // This syntactic gate also applies during structural validation of
            // unused templates. Check nominal layouts once the catalog exists.
            let leaf = |t: &Type| {
                scalar_token(t).is_some() || matches!(t, Type::Named(_, p) if p.is_empty())
            };
            if !leaf(&t) && !matches!(&t, Type::Array(elem, _) if leaf(elem)) {
                return Err(error(
                    span,
                    "generic function argument requires a concrete bounded owned type",
                ));
            }
            concrete.push(t);
        }
        let const_args = args[type_count..]
            .iter()
            .map(|arg| self.bounded_const_arg(arg, span, depth + 1))
            .collect::<R<Vec<_>>>()?;
        let mangled = function_instance_name(name, &concrete, &const_args, span)?;
        if !self.validation_only && !self.fn_instances.contains(&mangled) {
            if self.fn_instances.len() >= MAX_INSTANCES {
                return Err(error(
                    span,
                    format!("generic function monomorphization limit {MAX_INSTANCES} exceeded"),
                ));
            }
            // Reserve before processing the function body. Recursive calls
            // reuse this name, and the ordinary typed call graph rejects any
            // actual cycle after the bounded worklist has been expanded.
            // Validate phantom arguments as well; only the semantic ABI layer
            // knows a concrete nominal's owned layout and flattened width.
            self.function_arguments.extend(
                concrete
                    .iter()
                    .filter(|t| scalar_token(t).is_none())
                    .cloned()
                    .map(|t| (t, span)),
            );
            self.fn_instances.insert(mangled.clone());
            self.pending.push_back(FunctionInstance {
                template: f,
                name: mangled.clone(),
                args: concrete,
                const_args,
            });
        }
        Ok(mangled)
    }
    fn variant_arity(&self, name: &str, variant: &str, span: Span) -> R<usize> {
        let en = self
            .enums
            .get(name)
            .ok_or_else(|| error(span, format!("unknown enum '{name}'")))?;
        en.variants
            .iter()
            .find(|(n, _)| n == variant)
            .map(|(_, xs)| xs.len())
            .ok_or_else(|| {
                error(
                    span,
                    format!("unknown variant '{variant}' of enum '{name}'"),
                )
            })
    }
    /// Specialize a closed nominal enum. The tag and payload layout
    /// remain the existing concrete nominal layout after this pass.
    fn enum_name(&mut self, name: &str, args: &[Type], span: Span, depth: usize) -> R<String> {
        self.visit(depth, span)?;
        user_name(name, span)?;
        self.const_name(name, span)?;
        if self.substitution.contains_key(name) {
            return Err(error(
                span,
                format!(
                    "bound scalar type parameter '{name}' cannot name a nominal constructor or enum path"
                ),
            ));
        }
        let template = self.enums.get(name).copied().ok_or_else(|| {
            error(
                span,
                if self.structs.contains_key(name) {
                    format!("nominal type '{name}' is not an enum")
                } else {
                    format!("unknown enum '{name}'")
                },
            )
        })?;
        if template.generics.is_empty() {
            if !args.is_empty() {
                return Err(error(
                    span,
                    format!("non-generic enum '{name}' does not accept type arguments"),
                ));
            }
            return Ok(name.to_owned());
        }
        if args.len() != template.generics.len() {
            return Err(error(
                span,
                format!(
                    "generic enum '{name}' requires {} explicit type arguments, found {}",
                    template.generics.len(),
                    args.len()
                ),
            ));
        }
        let concrete_args = args
            .iter()
            .map(|arg| self.sum_arg(arg, span, depth + 1, true, true))
            .collect::<R<Vec<_>>>()?;
        let mangled = instance_name("enum", name, &concrete_args, span)?;
        if !self.validation_only && !self.enum_instances.contains_key(&mangled) {
            if self.instances.len() + self.enum_instances.len() >= MAX_INSTANCES {
                return Err(error(
                    span,
                    format!("generic nominal monomorphization limit {MAX_INSTANCES} exceeded"),
                ));
            }
            let mapping: BTreeMap<&str, &Type> = template
                .generics
                .iter()
                .map(String::as_str)
                .zip(&concrete_args)
                .collect();
            let mut variants = Vec::with_capacity(template.variants.len());
            for (variant, payload) in &template.variants {
                self.visit(depth + 1, template.span)?;
                let mut concrete = Vec::with_capacity(payload.len());
                for field in payload {
                    self.visit(depth + 2, template.span)?;
                    let t = if let Type::Named(param, _) = field {
                        (*mapping
                            .get(param.as_str())
                            .expect("validated bound parameter"))
                        .clone()
                    } else {
                        field.clone()
                    };
                    concrete.push(t);
                }
                variants.push((variant.clone(), concrete));
            }
            // Check every non-scalar argument, even a phantom parameter.
            // Validation-only placeholder traversals never add concrete checks
            // or instances. Actual specialized code goes through typed lowering.
            self.sum_arguments.extend(
                concrete_args
                    .iter()
                    .filter(|t| scalar_token(t).is_none())
                    .cloned()
                    .map(|t| (t, span)),
            );
            self.enum_instances.insert(
                mangled.clone(),
                ast::EnumDecl {
                    name: mangled.clone(),
                    generics: vec![],
                    variants,
                    span: template.span,
                },
            );
        }
        Ok(mangled)
    }
    fn named(
        &mut self,
        name: &str,
        args: &[Type],
        span: Span,
        ctor: bool,
        depth: usize,
    ) -> R<String> {
        self.visit(depth, span)?;
        user_name(name, span)?;
        self.const_name(name, span)?;
        if self.substitution.contains_key(name) {
            return Err(error(
                span,
                format!(
                    "bound scalar type parameter '{name}' cannot name a record constructor or generic type application"
                ),
            ));
        }
        if self.enums.contains_key(name) {
            if ctor {
                return Err(error(
                    span,
                    format!("nominal type '{name}' is not a record"),
                ));
            }
            return self.enum_name(name, args, span, depth + 1);
        }
        if let Some(template) = self.templates.get(name).copied() {
            let type_count = template.generics.len();
            let const_count = template.const_generics.len();
            if args.len() != type_count + const_count {
                let detail = if const_count == 0 {
                    format!("{type_count} explicit owned type arguments")
                } else {
                    format!("{type_count} explicit owned type and {const_count} const arguments")
                };
                return Err(error(
                    span,
                    format!(
                        "generic record '{name}' requires {detail}, found {}",
                        args.len()
                    ),
                ));
            }
            let concrete_args = args[..type_count]
                .iter()
                .map(|arg| {
                    self.sum_arg(arg, span, depth + 1, true, false)
                        .map_err(|e| {
                            error(
                                e.span,
                                e.message
                                    .replace("generic sum arguments", "generic record arguments"),
                            )
                        })
                })
                .collect::<R<Vec<_>>>()?;
            let const_args = args[type_count..]
                .iter()
                .map(|arg| self.bounded_const_arg(arg, span, depth + 1))
                .collect::<R<Vec<_>>>()?;
            self.record_instance(template, &concrete_args, &const_args, span, depth + 1)
        } else {
            if !self.names.contains(name) {
                return Err(error(
                    span,
                    if ctor {
                        format!("unknown record '{name}'")
                    } else {
                        format!("unknown nominal type '{name}'")
                    },
                ));
            }
            if !args.is_empty() {
                return Err(error(
                    span,
                    format!("non-generic nominal type '{name}' does not accept type arguments"),
                ));
            }
            Ok(name.to_owned())
        }
    }
    fn record_instance(
        &mut self,
        template: &'a ast::StructDecl,
        concrete_args: &[Type],
        const_args: &[usize],
        span: Span,
        depth: usize,
    ) -> R<String> {
        self.visit(depth, span)?;
        if concrete_args.len() != template.generics.len()
            || const_args.len() != template.const_generics.len()
        {
            return Err(error(span, "incomplete generic record specialization"));
        }
        let name = &template.name;
        let aggregate = concrete_args.iter().any(|t| scalar_token(t).is_none());
        let mut mangled = if aggregate {
            instance_name("record", name, concrete_args, span)?
        } else if const_args.is_empty() {
            format!("{PREFIX}{}_{name}", name.len())
        } else {
            format!(
                "{PREFIX}record_const_{}_{name}_{}",
                name.len(),
                concrete_args.len() + const_args.len()
            )
        };
        if !aggregate {
            for t in concrete_args {
                mangled.push('_');
                if !const_args.is_empty() {
                    mangled.push('t');
                }
                mangled.push_str(scalar_token(t).expect("scalar argument"));
            }
        }
        // Each closed argument token is self-delimiting. Const arguments are
        // ordered decimal capacities, not strings from the original source.
        for n in const_args {
            mangled.push_str(&format!("_c{n}"));
        }
        if (aggregate || !const_args.is_empty()) && mangled.len() > MAX_AGGREGATE_NAME_BYTES {
            return Err(error(
                span,
                "generic record instance name exceeds 4096 bytes",
            ));
        }
        if !self.validation_only && !self.instances.contains_key(&mangled) {
            if self.instances.len() + self.enum_instances.len() >= MAX_INSTANCES {
                return Err(error(
                    span,
                    format!("generic record monomorphization limit {MAX_INSTANCES} exceeded"),
                ));
            }
            let mapping: BTreeMap<&str, &Type> = template
                .generics
                .iter()
                .map(String::as_str)
                .zip(concrete_args)
                .collect();
            let capacities: BTreeMap<&str, usize> = template
                .const_generics
                .iter()
                .map(String::as_str)
                .zip(const_args.iter().copied())
                .collect();
            let mut fields = Vec::with_capacity(template.fields.len());
            for field in &template.fields {
                self.visit(depth + 1, field.span)?;
                let mut concrete = field.clone();
                concrete.ty = self.record_template_field(
                    &field.ty,
                    &mapping,
                    &capacities,
                    field.span,
                    depth + 1,
                )?;
                fields.push(concrete);
            }
            // A const generic may specialize a scalar generic child.
            // Recheck the shared cap after recursive child discovery.
            if self.instances.len() + self.enum_instances.len() >= MAX_INSTANCES {
                return Err(error(
                    span,
                    format!("generic record monomorphization limit {MAX_INSTANCES} exceeded"),
                ));
            }
            self.record_arguments.extend(
                concrete_args
                    .iter()
                    .filter(|t| scalar_token(t).is_none())
                    .cloned()
                    .map(|t| (t, span)),
            );
            self.instances.insert(
                mangled.clone(),
                ast::StructDecl {
                    name: mangled.clone(),
                    generics: vec![],
                    const_generics: vec![],
                    fields,
                    span: template.span,
                },
            );
        }
        Ok(mangled)
    }
    fn ty(&mut self, t: &Type, span: Span, depth: usize) -> R<Type> {
        self.visit(depth, span)?;
        Ok(match t {
            Type::Named(n, args) => {
                user_name(n, span)?;
                self.const_name(n, span)?;
                if let Some(t) = self.substitution.get(n) {
                    if !args.is_empty() {
                        return Err(error(
                            span,
                            "bound scalar type parameter does not accept type arguments",
                        ));
                    }
                    t.clone()
                } else {
                    Type::Named(self.named(n, args, span, false, depth + 1)?, vec![])
                }
            }
            Type::Array(elem, n) => Type::Array(Box::new(self.ty(elem, span, depth + 1)?), *n),
            Type::ArrayConst(elem, name) => {
                let n = self.array_capacity(name, span)?;
                Type::Array(Box::new(self.ty(elem, span, depth + 1)?), n)
            }
            Type::ConstArg(_) => {
                return Err(error(span, "const argument is not a standalone type"));
            }
            Type::Slice(elem) => Type::Slice(Box::new(self.ty(elem, span, depth + 1)?)),
            Type::Ref { mutable, inner } => Type::Ref {
                mutable: *mutable,
                inner: Box::new(self.ty(inner, span, depth + 1)?),
            },
            _ => t.clone(),
        })
    }
    fn local_type(&mut self, t: &Type, span: Span, depth: usize) -> R<Type> {
        if self.sequence_owner_functions
            && matches!(t, Type::Named(name, args) if name == "String" && args.is_empty())
        {
            self.visit(depth, span)?;
            return Ok(t.clone());
        }
        if self.sequence_profile
            && let Type::Named(name, args) = t
            && name == "Vec"
        {
            self.visit(depth, span)?;
            let [element] = args.as_slice() else {
                return Err(error(
                    span,
                    "Vec requires exactly one concrete element type",
                ));
            };
            return Ok(Type::Named(
                name.clone(),
                vec![self.ty(element, span, depth + 1)?],
            ));
        }
        self.ty(t, span, depth)
    }
    fn param(&mut self, p: &ast::Param, depth: usize) -> R<ast::Param> {
        self.visit(depth, p.span)?;
        user_name(&p.name, p.span)?;
        Ok(ast::Param {
            name: p.name.clone(),
            ty: if self.sequence_owner_functions {
                // Only an actual sequence-module formal may specialize a
                // concrete whole-owner reference. This does not admit a
                // reference local, return type or other owner profile.
                if let Type::Ref { mutable, inner } = &p.ty
                    && matches!(inner.as_ref(), Type::Named(name, _) if name == "Vec")
                {
                    self.visit(depth + 1, p.span)?;
                    Type::Ref {
                        mutable: *mutable,
                        inner: Box::new(self.local_type(inner, p.span, depth + 2)?),
                    }
                } else {
                    self.local_type(&p.ty, p.span, depth + 1)?
                }
            } else {
                self.ty(&p.ty, p.span, depth + 1)?
            },
            mutable: p.mutable,
            span: p.span,
        })
    }
    fn expr(&mut self, e: &ast::Expr, depth: usize) -> R<ast::Expr> {
        self.visit(depth, e.span)?;
        let d = depth + 1;
        let span = e.span;
        let kind = match &e.kind {
            E::Int(n) => E::Int(*n),
            E::Bool(v) => E::Bool(*v),
            E::ConstValue { ty, value } => {
                constants::validated(ty, *value, span)?;
                E::ConstValue {
                    ty: ty.clone(),
                    value: *value,
                }
            }
            E::Result => {
                if self.validation_only && !self.in_ensures {
                    return Err(error(span, "result is only valid in a postcondition"));
                }
                E::Result
            }
            E::Var(n) => {
                user_name(n, span)?;
                let bound = self.scopes.iter().rev().any(|scope| scope.contains_key(n));
                if let Some(n) = self.const_substitution.get(n) {
                    let value = ast::ConstScalar::Int(*n as i128);
                    constants::validated(&Type::U64, value, span)?;
                    E::ConstValue {
                        ty: Type::U64,
                        value,
                    }
                } else if !bound && let Some(v) = self.constants.get(n) {
                    E::ConstValue {
                        ty: v.ty.clone(),
                        value: v.value,
                    }
                } else {
                    if self.validation_only && !bound {
                        return Err(error(
                            span,
                            format!("unknown local '{n}' in generic template"),
                        ));
                    }
                    E::Var(n.clone())
                }
            }
            E::Old(x) => {
                if self.validation_only {
                    if !self.in_ensures {
                        return Err(error(span, "old is only valid in a postcondition"));
                    }
                    let inner = if let E::Deref(reference) = &x.kind {
                        reference.as_ref()
                    } else {
                        x.as_ref()
                    };
                    let E::Var(n) = &inner.kind else {
                        return Err(error(
                            span,
                            "old expects a function parameter name or dereferenced shared parameter",
                        ));
                    };
                    if self.scopes.iter().rposition(|scope| scope.contains_key(n)) != Some(0) {
                        return Err(error(
                            span,
                            "old expects a function parameter, not a local binder",
                        ));
                    }
                }
                E::Old(Box::new(self.expr(x, d)?))
            }
            E::Unary(op, x) => E::Unary(*op, Box::new(self.expr(x, d)?)),
            E::Binary(op, l, r) => {
                E::Binary(*op, Box::new(self.expr(l, d)?), Box::new(self.expr(r, d)?))
            }
            E::Index(l, r) => E::Index(Box::new(self.expr(l, d)?), Box::new(self.expr(r, d)?)),
            E::RangeIndex { base, start, end } => E::RangeIndex {
                base: Box::new(self.expr(base, d)?),
                start: Box::new(self.expr(start, d)?),
                end: Box::new(self.expr(end, d)?),
            },
            E::Len(x) => E::Len(Box::new(self.expr(x, d)?)),
            E::Array(xs) => E::Array(self.exprs(xs, d)?),
            E::GenericCall {
                name,
                type_args,
                args,
            } => {
                if self.sequence_profile && name == "vec_empty" {
                    let [element] = type_args.as_slice() else {
                        return Err(error(
                            span,
                            "vec_empty requires exactly one concrete element type",
                        ));
                    };
                    if !args.is_empty() {
                        return Err(error(span, "vec_empty takes no value arguments"));
                    }
                    E::GenericCall {
                        name: name.clone(),
                        type_args: vec![self.ty(element, span, d)?],
                        args: vec![],
                    }
                } else {
                    let name = self.generic_call(name, type_args, args.len(), span, d)?;
                    E::Call(name, self.exprs(args, d)?)
                }
            }
            E::Call(n, xs) => {
                path(n, span)?;
                self.const_name(n, span)?;
                if let Some((en, v)) = n.split_once("::") {
                    self.enum_name(en, &[], span, d)?;
                    if self.validation_only {
                        let arity = self.variant_arity(en, v, span)?;
                        if arity == 0 || arity != xs.len() {
                            return Err(error(
                                span,
                                format!(
                                    "variant '{v}' requires {arity} payload fields; unit variants use bare syntax"
                                ),
                            ));
                        }
                    }
                } else if let Some(f) = self.functions.get(n.as_str()) {
                    if f.is_generic() {
                        let name = self.inferred_call(f, xs, span, d)?;
                        return Ok(ast::Expr {
                            kind: E::Call(name, self.exprs(xs, d)?),
                            span,
                        });
                    }
                    if self.validation_only
                        && (self.in_spec || xs.len() != f.params.len() || n == "main")
                    {
                        return Err(error(
                            span,
                            format!("invalid call to '{n}' in generic template"),
                        ));
                    }
                } else if self.validation_only {
                    return Err(error(
                        span,
                        format!("unknown function '{n}' in generic template"),
                    ));
                }
                E::Call(n.clone(), self.exprs(xs, d)?)
            }
            E::Cast { target, operand } => E::Cast {
                target: self.ty(target, span, d)?,
                operand: Box::new(self.expr(operand, d)?),
            },
            E::Record {
                name,
                type_args,
                fields,
            } => {
                if self.validation_only {
                    let decl = self
                        .structs
                        .get(name.as_str())
                        .ok_or_else(|| error(span, format!("unknown record '{name}'")))?;
                    let mut seen = BTreeSet::new();
                    for (n, x) in fields {
                        if !decl.fields.iter().any(|f| &f.name == n) || !seen.insert(n) {
                            return Err(error(
                                x.span,
                                format!(
                                    "unknown or duplicate initializer '{n}' in generic template"
                                ),
                            ));
                        }
                    }
                    if seen.len() != decl.fields.len() {
                        return Err(error(
                            span,
                            "missing record initializer in generic template",
                        ));
                    }
                }
                let name = self.named(name, type_args, span, true, d)?;
                let mut out = vec![];
                for (n, x) in fields {
                    user_name(n, x.span)?;
                    out.push((n.clone(), self.expr(x, d)?));
                }
                E::Record {
                    name,
                    type_args: vec![],
                    fields: out,
                }
            }
            E::TraitCall {
                implementer,
                interface,
                name,
                name_span,
                args,
            } => {
                if self.in_spec {
                    return Err(error(
                        *name_span,
                        "trait calls are not supported in pure specifications",
                    ));
                }
                let Type::Named(binder, params) = implementer else {
                    return Err(error(*name_span, "unelaborated concrete trait call"));
                };
                if !params.is_empty()
                    || self.trait_metadata.bound(&self.active_template, binder)
                        != Some(interface.as_str())
                {
                    return Err(error(
                        *name_span,
                        "qualified call must use the exact declared trait bound",
                    ));
                }
                let arity = self
                    .trait_metadata
                    .member_arity(interface, name)
                    .ok_or_else(|| error(*name_span, "unknown trait member"))?;
                if args.len() != arity {
                    return Err(error(
                        *name_span,
                        format!("trait member expects {arity} arguments"),
                    ));
                }
                if self.validation_only {
                    E::TraitCall {
                        implementer: implementer.clone(),
                        interface: interface.clone(),
                        name: name.clone(),
                        name_span: *name_span,
                        args: self.exprs(args, d)?,
                    }
                } else {
                    let actual = self
                        .substitution
                        .get(binder)
                        .ok_or_else(|| error(*name_span, "missing concrete trait substitution"))?;
                    let target = self
                        .trait_metadata
                        .method(interface, actual, name)
                        .ok_or_else(|| error(*name_span, "no matching concrete trait method"))?
                        .to_owned();
                    E::Call(target, self.exprs(args, d)?)
                }
            }
            E::MethodCall { .. } => {
                return Err(error(span, "unelaborated method call"));
            }
            E::Field(base, n) => {
                user_name(n, span)?;
                E::Field(Box::new(self.expr(base, d)?), n.clone())
            }
            E::EnumVariant {
                name,
                type_args,
                variant,
            } => {
                user_name(variant, span)?;
                let concrete = self.enum_name(name, type_args, span, d)?;
                let arity = self.variant_arity(name, variant, span)?;
                if arity != 0 {
                    return Err(error(
                        span,
                        format!("variant '{variant}' requires {arity} payload fields"),
                    ));
                }
                E::EnumVariant {
                    name: concrete,
                    type_args: vec![],
                    variant: variant.clone(),
                }
            }
            E::EnumConstruct {
                name,
                type_args,
                variant,
                args,
            } => {
                user_name(variant, span)?;
                let concrete = self.enum_name(name, type_args, span, d)?;
                let arity = self.variant_arity(name, variant, span)?;
                if arity == 0 || args.len() != arity {
                    return Err(error(
                        span,
                        format!(
                            "variant '{variant}' requires {arity} payload fields; unit variants use bare syntax"
                        ),
                    ));
                }
                E::Call(format!("{concrete}::{variant}"), self.exprs(args, d)?)
            }
            E::IsVariant {
                value,
                enum_name,
                type_args,
                variant,
            } => {
                user_name(variant, span)?;
                let concrete = self.enum_name(enum_name, type_args, span, d)?;
                self.variant_arity(enum_name, variant, span)?;
                E::IsVariant {
                    value: Box::new(self.expr(value, d)?),
                    enum_name: concrete,
                    type_args: vec![],
                    variant: variant.clone(),
                }
            }
            E::Payload {
                value,
                enum_name,
                type_args,
                variant,
                index,
            } => {
                user_name(variant, span)?;
                let concrete = self.enum_name(enum_name, type_args, span, d)?;
                if *index >= self.variant_arity(enum_name, variant, span)? {
                    return Err(error(span, "payload field index out of range"));
                }
                E::Payload {
                    value: Box::new(self.expr(value, d)?),
                    enum_name: concrete,
                    type_args: vec![],
                    variant: variant.clone(),
                    index: *index,
                }
            }
            E::Borrow { mutable, expr } => {
                self.const_place(expr)?;
                E::Borrow {
                    mutable: *mutable,
                    expr: Box::new(self.expr(expr, d)?),
                }
            }
            E::Deref(x) => E::Deref(Box::new(self.expr(x, d)?)),
            E::Quantifier {
                universal,
                name,
                ty,
                lower,
                upper,
                body,
            } => {
                user_name(name, span)?;
                let ty = self.ty(ty, span, d)?;
                let lower = Box::new(self.expr(lower, d)?);
                let upper = Box::new(self.expr(upper, d)?);
                self.scopes.push(BTreeMap::new());
                self.bind(name, span)?;
                let body = self.expr(body, d).map(Box::new);
                self.scopes.pop();
                E::Quantifier {
                    universal: *universal,
                    name: name.clone(),
                    ty,
                    lower,
                    upper,
                    body: body?,
                }
            }
        };
        Ok(ast::Expr { kind, span })
    }
    fn exprs(&mut self, xs: &[ast::Expr], depth: usize) -> R<Vec<ast::Expr>> {
        xs.iter().map(|x| self.expr(x, depth)).collect()
    }
    fn optional(&mut self, x: &Option<ast::Expr>, depth: usize) -> R<Option<ast::Expr>> {
        x.as_ref().map(|x| self.expr(x, depth)).transpose()
    }
    fn body(&mut self, xs: &[ast::Stmt], depth: usize) -> R<Vec<ast::Stmt>> {
        self.scopes.push(BTreeMap::new());
        let result = xs.iter().map(|s| self.stmt(s, depth)).collect();
        self.scopes.pop();
        result
    }
    fn stmt(&mut self, s: &ast::Stmt, depth: usize) -> R<ast::Stmt> {
        self.visit(depth, s.span)?;
        let d = depth + 1;
        let span = s.span;
        let kind = match &s.kind {
            S::Block(body) => S::Block(self.body(body, d)?),
            S::Let {
                name,
                ty,
                mutable,
                value,
            } => {
                user_name(name, span)?;
                let source_ty = ty.as_ref();
                let ty = source_ty.map(|t| self.local_type(t, span, d)).transpose()?;
                let normalized = self.expr(value, d)?;
                let inferred = if source_ty.is_none() {
                    self.initializer_evidence(value, &normalized, d)?
                } else {
                    None
                };
                self.bind(name, span)?;
                if let (Some(source), Some(ty)) = (source_ty, &ty) {
                    self.remember_type(name, source, ty);
                } else if let Some(evidence) = inferred {
                    self.remember_type(name, &evidence.source, &evidence.canonical);
                }
                S::Let {
                    name: name.clone(),
                    ty,
                    mutable: *mutable,
                    value: normalized,
                }
            }
            S::Assign { target, value } => {
                self.const_place(target)?;
                S::Assign {
                    target: self.expr(target, d)?,
                    value: self.expr(value, d)?,
                }
            }
            S::If {
                condition,
                then_body,
                else_body,
            } => S::If {
                condition: self.expr(condition, d)?,
                then_body: self.body(then_body, d)?,
                else_body: self.body(else_body, d)?,
            },
            S::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                let condition = self.expr(condition, d)?;
                self.in_spec = true;
                let invariants = self.exprs(invariants, d)?;
                let decreases = self.optional(decreases, d)?;
                self.in_spec = false;
                self.loop_depth += 1;
                let body = self.body(body, d);
                self.loop_depth -= 1;
                S::While {
                    condition,
                    invariants,
                    decreases,
                    body: body?,
                }
            }
            S::ForRange {
                name,
                ty,
                start,
                end,
                invariants,
                body,
            } => {
                user_name(name, span)?;
                let source_ty = ty;
                let ty = self.ty(source_ty, span, d)?;
                // Endpoints are outer-scope executable expressions; only
                // the following invariants and body see the induction name.
                let start = self.expr(start, d)?;
                let end = self.expr(end, d)?;
                self.scopes.push(BTreeMap::new());
                self.bind(name, span)?;
                self.remember_type(name, source_ty, &ty);
                self.in_spec = true;
                let invariants = self.exprs(invariants, d)?;
                self.in_spec = false;
                self.loop_depth += 1;
                let body = body
                    .iter()
                    .map(|stmt| self.stmt(stmt, d))
                    .collect::<R<Vec<_>>>();
                self.loop_depth -= 1;
                self.scopes.pop();
                S::ForRange {
                    name: name.clone(),
                    ty,
                    start,
                    end,
                    invariants,
                    body: body?,
                }
            }
            S::Match { scrutinee, arms }
                if self.sequence_owner_functions
                    && matches!(&scrutinee.kind, E::Call(name, _) if name == "string_try_from_utf8") =>
            {
                // Preserve only the exact immediate owning conversion. It is
                // neither a Copy sum specialization nor a storable Result.
                let scrutinee = self.expr(scrutinee, d)?;
                let expected = [
                    Type::Named("String".into(), vec![]),
                    Type::Named("Vec".into(), vec![Type::U8]),
                ];
                if arms.len() != 2 {
                    return Err(error(span, "UTF-8 conversion requires exactly Ok and Err"));
                }
                let mut out = Vec::new();
                for arm in arms {
                    self.visit(d, arm.span)?;
                    if arm.enum_name != "Result"
                        || arm.type_args != expected
                        || !matches!(arm.variant.as_str(), "Ok" | "Err")
                        || arm.bindings.len() != 1
                    {
                        return Err(error(
                            arm.span,
                            "UTF-8 conversion requires exact Result<String,Vec<u8>> payload patterns",
                        ));
                    }
                    self.scopes.push(BTreeMap::new());
                    for name in &arm.bindings {
                        self.visit(d + 1, arm.span)?;
                        user_name(name, arm.span)?;
                        self.bind(name, arm.span)?;
                    }
                    let body = arm
                        .body
                        .iter()
                        .map(|stmt| self.stmt(stmt, d + 1))
                        .collect::<R<_>>();
                    self.scopes.pop();
                    out.push(ast::MatchArm {
                        enum_name: arm.enum_name.clone(),
                        type_args: arm.type_args.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        body: body?,
                        span: arm.span,
                    });
                }
                S::Match {
                    scrutinee,
                    arms: out,
                }
            }
            S::Match { scrutinee, arms }
                if self.sequence_profile
                    && matches!(&scrutinee.kind, E::Call(name, _) if matches!(name.as_str(), "vec_try_pop" | "vec_try_replace")) =>
            {
                let scrutinee = self.expr(scrutinee, d)?;
                if arms.len() != 2 {
                    return Err(error(
                        span,
                        "sequence outcome requires exactly Some and None arms",
                    ));
                }
                let mut out = Vec::new();
                for arm in arms {
                    self.visit(d, arm.span)?;
                    let [element] = arm.type_args.as_slice() else {
                        return Err(error(
                            arm.span,
                            "sequence outcome pattern requires exact Option::<T>",
                        ));
                    };
                    if arm.enum_name != "Option"
                        || !matches!(
                            (arm.variant.as_str(), arm.bindings.len()),
                            ("Some", 1) | ("None", 0)
                        )
                    {
                        return Err(error(
                            arm.span,
                            "sequence outcome requires Some(value) or None",
                        ));
                    }
                    let concrete = self.ty(element, arm.span, d + 1)?;
                    self.scopes.push(BTreeMap::new());
                    for name in &arm.bindings {
                        self.visit(d + 1, arm.span)?;
                        user_name(name, arm.span)?;
                        self.bind(name, arm.span)?;
                    }
                    let body = arm
                        .body
                        .iter()
                        .map(|stmt| self.stmt(stmt, d + 1))
                        .collect::<R<_>>();
                    self.scopes.pop();
                    out.push(ast::MatchArm {
                        enum_name: "Option".into(),
                        type_args: vec![concrete],
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        body: body?,
                        span: arm.span,
                    });
                }
                S::Match {
                    scrutinee,
                    arms: out,
                }
            }
            S::Match { scrutinee, arms } => {
                let scrutinee = self.expr(scrutinee, d)?;
                if self.validation_only {
                    let first = arms
                        .first()
                        .ok_or_else(|| error(span, "empty match in generic template"))?;
                    let en = self
                        .enums
                        .get(first.enum_name.as_str())
                        .ok_or_else(|| error(span, "unknown enum in generic match"))?;
                    let mut patterns = BTreeSet::new();
                    // Even without a concrete instance, disagreement
                    // between two explicit scalar arguments in one type
                    // position can never denote the same nominal enum.
                    // A bound type parameter is deliberately left
                    // unresolved here: it may agree with another binder
                    // or concrete scalar at a later actual instantiation.
                    let mut known_arguments = vec![None; en.generics.len()];
                    for arm in arms {
                        if arm.enum_name != first.enum_name
                            || !patterns.insert(&arm.variant)
                            || !en.variants.iter().any(|(n, _)| n == &arm.variant)
                        {
                            return Err(error(
                                arm.span,
                                "invalid or duplicate match variant in generic template",
                            ));
                        }
                        for (known, arg) in known_arguments.iter_mut().zip(&arm.type_args) {
                            if let Some(concrete) = scalar_token(arg) {
                                if known.is_some_and(|prior| prior != concrete) {
                                    return Err(error(
                                        arm.span,
                                        "match arms must use the same nominal enum specialization",
                                    ));
                                }
                                *known = Some(concrete);
                            }
                        }
                    }
                    if patterns.len() != en.variants.len() {
                        return Err(error(span, "nonexhaustive match in generic template"));
                    }
                }
                let mut out = vec![];
                for arm in arms {
                    self.visit(d, arm.span)?;
                    user_name(&arm.variant, arm.span)?;
                    let concrete = self.enum_name(&arm.enum_name, &arm.type_args, arm.span, d)?;
                    if self.validation_only
                        && arm.bindings.len()
                            != self.variant_arity(&arm.enum_name, &arm.variant, arm.span)?
                    {
                        return Err(error(
                            arm.span,
                            "match payload binding count mismatch in generic template",
                        ));
                    }
                    self.scopes.push(BTreeMap::new());
                    for n in &arm.bindings {
                        self.visit(d + 1, arm.span)?;
                        user_name(n, arm.span)?;
                        self.bind(n, arm.span)?;
                    }
                    let body = arm
                        .body
                        .iter()
                        .map(|s| self.stmt(s, d + 1))
                        .collect::<R<_>>();
                    self.scopes.pop();
                    out.push(ast::MatchArm {
                        enum_name: concrete,
                        type_args: vec![],
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        body: body?,
                        span: arm.span,
                    });
                }
                if !self.validation_only
                    && let Some(first) = out.first()
                    && let Some(mismatch) = out.iter().find(|arm| arm.enum_name != first.enum_name)
                {
                    return Err(error(
                        mismatch.span,
                        "match arms must use the same nominal enum specialization",
                    ));
                }
                S::Match {
                    scrutinee,
                    arms: out,
                }
            }
            S::Break | S::Continue => {
                let keyword = if matches!(s.kind, S::Break) {
                    "break"
                } else {
                    "continue"
                };
                if self.loop_depth == 0 || self.in_spec {
                    return Err(error(
                        span,
                        format!("{keyword} requires an enclosing executable loop"),
                    ));
                }
                s.kind.clone()
            }
            S::Return(x) => S::Return(self.optional(x, d)?),
            S::Assert(x) => S::Assert(self.expr(x, d)?),
            S::Expr(x) => S::Expr(self.expr(x, d)?),
        };
        Ok(ast::Stmt { kind, span })
    }
    fn function(
        &mut self,
        f: &ast::Function,
        name: String,
        args: &[Type],
        const_args: &[usize],
    ) -> R<ast::Function> {
        self.visit(0, f.span)?;
        if args.len() != f.generics.len() || const_args.len() != f.const_generics.len() {
            return Err(error(f.span, "incomplete generic function substitution"));
        }
        if self.validation_only && f.decreases.is_some() {
            return Err(error(
                f.span,
                "function-level decreases is not supported; recursive calls are not supported",
            ));
        }
        self.active_template.clone_from(&f.name);
        self.substitution = f
            .generics
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        self.const_substitution = f
            .const_generics
            .iter()
            .cloned()
            .zip(const_args.iter().copied())
            .collect();
        self.scopes = vec![BTreeMap::new()];
        let params = f
            .params
            .iter()
            .map(|p| {
                let source_ty = &p.ty;
                let p = self.param(p, 1)?;
                self.bind(&p.name, p.span)?;
                self.remember_type(&p.name, source_ty, &p.ty);
                Ok(p)
            })
            .collect::<R<_>>()?;
        let ret = if self.sequence_owner_functions {
            self.local_type(&f.ret, f.span, 1)?
        } else {
            self.ty(&f.ret, f.span, 1)?
        };
        self.in_spec = true;
        let requires = self.exprs(&f.requires, 1)?;
        self.in_ensures = true;
        let ensures = self.exprs(&f.ensures, 1)?;
        self.in_ensures = false;
        let decreases = self.optional(&f.decreases, 1)?;
        self.in_spec = false;
        let body = self.body(&f.body, 1)?;
        self.substitution.clear();
        self.const_substitution.clear();
        self.scopes.clear();
        self.active_template.clear();
        Ok(ast::Function {
            name,
            generics: vec![],
            const_generics: vec![],
            params,
            ret,
            total: f.total,
            verified: f.verified,
            effects: f.effects.clone(),
            requires,
            ensures,
            decreases,
            body,
            span: f.span,
        })
    }
}

fn array_capacity(constants: &constants::Constants, name: &str, span: Span) -> R<usize> {
    user_name(name, span)?;
    let value = constants
        .get(name)
        .ok_or_else(|| error(span, format!("unknown array capacity constant '{name}'")))?;
    let (Type::U64, ast::ConstScalar::Int(n)) = (&value.ty, value.value) else {
        return Err(error(
            span,
            format!("array capacity constant '{name}' must have exact u64 type"),
        ));
    };
    usize::try_from(n).map_err(|_| {
        error(
            span,
            format!("array capacity '{name}' exceeds the host index range"),
        )
    })
}
fn bounded_capacity(n: usize, span: Span) -> R<usize> {
    if n > MAX_RECORD_ARRAY_ELEMENTS {
        Err(error(span, "const generic capacity exceeds 32"))
    } else {
        Ok(n)
    }
}

/// Bounded const argument checking is shared by ordinary specialization
/// and nested record templates. The caller supplies the declaration's
/// namespace for a named capacity.
fn resolve_const_argument(
    argument: &Type,
    span: Span,
    name_value: impl FnOnce(&str) -> R<usize>,
) -> R<usize> {
    match argument {
        Type::ConstArg(ast::ConstArgument::Literal(n)) => usize::try_from(*n)
            .ok()
            .filter(|n| *n <= MAX_RECORD_ARRAY_ELEMENTS)
            .ok_or_else(|| error(span, "const generic capacity exceeds 32")),
        Type::ConstArg(ast::ConstArgument::Name(name)) => bounded_capacity(name_value(name)?, span),
        _ => Err(error(
            span,
            "const generic argument requires explicit 'const' marker",
        )),
    }
}

fn scalar_template_field(t: &Type, parameters: &BTreeSet<&str>, span: Span) -> R<bool> {
    if scalar_token(t).is_some() {
        return Ok(true);
    }
    if let Type::Named(n, args) = t {
        user_name(n, span)?;
        return Ok(args.is_empty() && parameters.contains(n.as_str()));
    }
    Ok(false)
}

fn owned_template_leaf(
    t: &Type,
    parameters: &BTreeSet<&str>,
    capacities: &BTreeSet<&str>,
    structs: &BTreeMap<&str, &ast::StructDecl>,
    constants: &constants::Constants,
    span: Span,
) -> R<()> {
    if scalar_template_field(t, parameters, span)? {
        return Ok(());
    }
    if let Type::Named(n, args) = t
        && !parameters.contains(n.as_str())
        && let Some(child) = structs.get(n.as_str())
    {
        let types = child.generics.len();
        let consts = child.const_generics.len();
        if args.len() != types + consts {
            return Err(error(
                span,
                "record child requires exact type and const argument count",
            ));
        }
        for arg in &args[..types] {
            if !scalar_template_field(arg, parameters, span)? {
                return Err(error(span, "record child requires scalar type arguments"));
            }
        }
        for arg in &args[types..] {
            if let Type::ConstArg(ast::ConstArgument::Name(name)) = arg
                && capacities.contains(name.as_str())
            {
                // The enclosing parameter is itself validated and bounded
                // for every concrete specialization. No caller binding used.
                user_name(name, span)?;
            } else {
                resolve_const_argument(arg, span, |name| array_capacity(constants, name, span))?;
            }
        }
        return Ok(());
    }
    Err(error(
        span,
        "const-generic record field requires scalar or concrete owned record leaf",
    ))
}

fn template_valid(
    item: &ast::StructDecl,
    structs: &BTreeMap<&str, &ast::StructDecl>,
    constants: &constants::Constants,
) -> R<()> {
    if !(1..=4).contains(
        &item
            .generics
            .len()
            .saturating_add(item.const_generics.len()),
    ) {
        return Err(error(
            item.span,
            "generic record requires 1..=4 total type/const parameters",
        ));
    }
    if !(1..=16).contains(&item.fields.len()) {
        return Err(error(item.span, "generic record requires 1..=16 fields"));
    }
    let mut parameters = BTreeSet::new();
    for p in &item.generics {
        user_name(p, item.span)?;
        if !parameters.insert(p.as_str()) {
            return Err(error(
                item.span,
                format!("duplicate generic parameter '{p}'"),
            ));
        }
    }
    let mut capacities = BTreeSet::new();
    for p in &item.const_generics {
        user_name(p, item.span)?;
        if parameters.contains(p.as_str()) || !capacities.insert(p.as_str()) {
            return Err(error(
                item.span,
                format!("duplicate generic parameter '{p}'"),
            ));
        }
    }
    let mut fields = BTreeSet::new();
    for field in &item.fields {
        user_name(&field.name, field.span)?;
        if !fields.insert(&field.name) {
            return Err(error(
                field.span,
                format!("duplicate record field '{}'", field.name),
            ));
        }
        if field.mutable {
            return Err(error(field.span, "generic record field must be immutable"));
        }
        if item.const_generics.is_empty() {
            if !scalar_template_field(&field.ty, &parameters, field.span)? {
                return Err(error(
                    field.span,
                    "generic record field must be a scalar integer/bool or an exact bound type parameter",
                ));
            }
        } else {
            match &field.ty {
                Type::Array(elem, n) => {
                    bounded_capacity(*n, field.span)?;
                    owned_template_leaf(
                        elem,
                        &parameters,
                        &capacities,
                        structs,
                        constants,
                        field.span,
                    )?;
                }
                Type::ArrayConst(elem, name) => {
                    user_name(name, field.span)?;
                    if !capacities.contains(name.as_str()) {
                        bounded_capacity(array_capacity(constants, name, field.span)?, field.span)?;
                    }
                    owned_template_leaf(
                        elem,
                        &parameters,
                        &capacities,
                        structs,
                        constants,
                        field.span,
                    )?;
                }
                _ => owned_template_leaf(
                    &field.ty,
                    &parameters,
                    &capacities,
                    structs,
                    constants,
                    field.span,
                )?,
            }
        }
    }
    Ok(())
}

/// Direct nested const-bearing owned record declarations must form a
/// DAG even when no concrete specialization is requested. In particular
/// zero-length fields and differently forwarded const arguments do not
/// make a recursive declaration admissible. Ordinary concrete record
/// dependencies still pass the independent record-layout checker.
fn check_const_record_dag(templates: &BTreeMap<&str, &ast::StructDecl>) -> R<()> {
    let nodes: Vec<_> = templates
        .values()
        .copied()
        .filter(|item| !item.const_generics.is_empty())
        .collect();
    let ids: BTreeMap<_, _> = nodes
        .iter()
        .enumerate()
        .map(|(id, item)| (item.name.as_str(), id))
        .collect();
    let mut edges = vec![vec![]; nodes.len()];
    let mut indegree = vec![0usize; nodes.len()];
    for (id, item) in nodes.iter().enumerate() {
        for field in &item.fields {
            let leaf = match &field.ty {
                Type::Array(elem, _) | Type::ArrayConst(elem, _) => elem.as_ref(),
                other => other,
            };
            if let Type::Named(name, _) = leaf
                && !item.generics.contains(name)
                && let Some(&child) = ids.get(name.as_str())
            {
                edges[id].push(child);
                indegree[child] += 1;
            }
        }
    }
    let mut ready: VecDeque<_> = (0..nodes.len()).filter(|&id| indegree[id] == 0).collect();
    while let Some(id) = ready.pop_front() {
        for &child in &edges[id] {
            indegree[child] -= 1;
            if indegree[child] == 0 {
                ready.push_back(child);
            }
        }
    }
    if let Some(id) = indegree.iter().position(|&n| n != 0) {
        return Err(error(
            nodes[id].span,
            "recursive nested const-generic record layout",
        ));
    }
    Ok(())
}

fn enum_template_valid(item: &ast::EnumDecl) -> R<()> {
    if !(1..=4).contains(&item.generics.len()) {
        return Err(error(
            item.span,
            "generic enum requires 1..=4 type parameters",
        ));
    }
    if !(1..=16).contains(&item.variants.len()) {
        return Err(error(item.span, "generic enum requires 1..=16 variants"));
    }
    let mut parameters = BTreeSet::new();
    for p in &item.generics {
        user_name(p, item.span)?;
        if !parameters.insert(p.as_str()) {
            return Err(error(
                item.span,
                format!("duplicate generic parameter '{p}'"),
            ));
        }
    }
    let mut names = BTreeSet::new();
    let mut slots = 0usize;
    for (name, payload) in &item.variants {
        user_name(name, item.span)?;
        if !names.insert(name) {
            return Err(error(item.span, format!("duplicate enum variant '{name}'")));
        }
        slots = slots
            .checked_add(payload.len())
            .ok_or_else(|| error(item.span, "payload slot count overflow"))?;
        if slots > 15 {
            return Err(error(
                item.span,
                "generic enum requires at most 15 total payload slots",
            ));
        }
        for field in payload {
            let scalar = scalar_token(field).is_some();
            let bound = if let Type::Named(n, args) = field {
                user_name(n, item.span)?;
                args.is_empty() && parameters.contains(n.as_str())
            } else {
                false
            };
            if !(scalar || bound) {
                return Err(error(
                    item.span,
                    "generic enum payload must be a scalar integer/bool or an exact bound type parameter",
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn preprocess(program: &ast::Program) -> R<Concrete> {
    preprocess_profile(program, false, false)
}

/// The exact closed sequence signature is checked by the separate lowerer
/// before selecting this preprocessing profile.
pub(super) fn preprocess_sequence(program: &ast::Program) -> R<Concrete> {
    preprocess_profile(program, true, false)
}

/// Only the explicit sequence module may specialize top-level owner
/// parameter/result types. The pure and single-frame routes stay unchanged.
pub(super) fn preprocess_sequence_module(program: &ast::Program) -> R<Concrete> {
    preprocess_profile(program, true, true)
}

fn preprocess_profile(
    program: &ast::Program,
    sequence_profile: bool,
    sequence_owner_functions: bool,
) -> R<Concrete> {
    if program.structs.len().saturating_add(program.enums.len()) > MAX_NOMINALS {
        return Err(error(Span::default(), "nominal declaration limit exceeded"));
    }
    program.trait_metadata.validate(program)?;
    let mut m = Mono {
        templates: BTreeMap::new(),
        names: BTreeSet::new(),
        instances: BTreeMap::new(),
        enum_instances: BTreeMap::new(),
        record_arguments: vec![],
        sum_arguments: vec![],
        function_arguments: vec![],
        remaining: MAX_NODES,
        sequence_profile,
        sequence_owner_functions,
        functions: BTreeMap::new(),
        scalar_only_generic_functions: &program.scalar_only_generic_functions,
        trait_metadata: &program.trait_metadata,
        active_template: String::new(),
        structs: BTreeMap::new(),
        enums: BTreeMap::new(),
        fn_instances: BTreeSet::new(),
        pending: VecDeque::new(),
        substitution: BTreeMap::new(),
        const_substitution: BTreeMap::new(),
        validation_only: false,
        in_spec: false,
        in_ensures: false,
        loop_depth: 0,
        scopes: vec![],
        constants: constants::evaluate(program)?,
    };
    // Validate all source declarations, including unused templates, before
    // introducing compiler-owned names. Function names participate in the
    // collision set but are not usable as concrete type names.
    let mut function_names = BTreeSet::new();
    for f in &program.functions {
        m.visit(0, f.span)?;
        user_name(&f.name, f.span)?;
        m.functions.insert(&f.name, f);
        if f.is_generic() {
            if f.name == "main" {
                return Err(error(f.span, "generic main is not supported"));
            }
            if !(1..=4).contains(&f.generics.len().saturating_add(f.const_generics.len())) {
                return Err(error(
                    f.span,
                    if f.const_generics.is_empty() {
                        "generic function requires 1..=4 type parameters"
                    } else {
                        "generic function requires 1..=4 total type and const parameters"
                    },
                ));
            }
            let mut names = BTreeSet::new();
            for p in f.generics.iter().chain(&f.const_generics) {
                user_name(p, f.span)?;
                if !names.insert(p) {
                    return Err(error(f.span, format!("duplicate generic parameter '{p}'")));
                }
            }
        }
        if !function_names.insert(f.name.as_str()) {
            return Err(error(f.span, format!("duplicate function '{}'", f.name)));
        }
    }
    for name in &program.scalar_only_generic_functions {
        if !m
            .functions
            .get(name.as_str())
            .is_some_and(|f| f.is_generic())
        {
            return Err(error(
                Span::default(),
                "scalar-only restriction must name a generic function template",
            ));
        }
    }
    for item in &program.structs {
        if function_names.contains(item.name.as_str()) || m.names.contains(item.name.as_str()) {
            return Err(error(
                item.span,
                format!("duplicate or conflicting record name '{}'", item.name),
            ));
        }
        m.declare_name(&item.name, item.span)?;
        m.structs.insert(&item.name, item);
        if !item.generics.is_empty() || !item.const_generics.is_empty() {
            m.templates.insert(&item.name, item);
        }
    }
    // Complete declaration catalog first so const-bearing templates may
    // reference later ordinary records without order-dependent acceptance.
    for item in m.templates.values() {
        template_valid(item, &m.structs, &m.constants)?;
    }
    check_const_record_dag(&m.templates)?;
    for item in &program.enums {
        if !item.generics.is_empty() {
            enum_template_valid(item)?;
        }
        if function_names.contains(item.name.as_str()) || m.names.contains(item.name.as_str()) {
            return Err(error(
                item.span,
                format!("duplicate or conflicting enum name '{}'", item.name),
            ));
        }
        m.declare_name(&item.name, item.span)?;
        m.enums.insert(&item.name, item);
    }
    let mut out = ast::Program::default();
    for item in &program.structs {
        if item.generics.is_empty() && item.const_generics.is_empty() {
            let fields = item
                .fields
                .iter()
                .map(|f| m.param(f, 1))
                .collect::<R<_>>()?;
            out.structs.push(ast::StructDecl {
                name: item.name.clone(),
                generics: vec![],
                const_generics: vec![],
                fields,
                span: item.span,
            });
        }
    }
    for item in &program.enums {
        if !item.generics.is_empty() {
            continue;
        }
        let mut variants = vec![];
        for (name, fields) in &item.variants {
            m.visit(1, item.span)?;
            user_name(name, item.span)?;
            let fields = fields
                .iter()
                .map(|t| m.ty(t, item.span, 2))
                .collect::<R<_>>()?;
            variants.push((name.clone(), fields));
        }
        out.enums.push(ast::EnumDecl {
            name: item.name.clone(),
            generics: vec![],
            variants,
            span: item.span,
        });
    }
    // Validate unused templates structurally with placeholder scalar types,
    // without discovering instances or claiming type correctness. Operation
    // typing and proof checking occur only on real concrete bodies below.
    m.validation_only = true;
    for f in &program.functions {
        if f.is_generic() {
            m.function(
                f,
                f.name.clone(),
                &vec![Type::I64; f.generics.len()],
                &vec![0; f.const_generics.len()],
            )?;
        }
    }
    m.validation_only = false;
    for f in &program.functions {
        if !f.is_generic() {
            out.functions.push(m.function(f, f.name.clone(), &[], &[])?);
        }
    }
    while let Some(instance) = m.pending.pop_front() {
        out.functions.push(m.function(
            instance.template,
            instance.name,
            &instance.args,
            &instance.const_args,
        )?);
    }
    out.structs.extend(m.instances.into_values());
    out.enums.extend(m.enum_instances.into_values());
    Ok(Concrete {
        program: out,
        record_arguments: m.record_arguments,
        sum_arguments: m.sum_arguments,
        function_arguments: m.function_arguments,
    })
}
