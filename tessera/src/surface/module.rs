//! Sequential checking of named proof modules. Only fully checked closed terms
//! enter the elaboration environment; the environment contains no assumptions.
use super::{Globals, Node, NodeKind, elaborate::elaborate, parse_module_tree, valid_name};
use crate::kernel::{Budget, KResult, KernelError, Limits, Term, check_closed};
use std::collections::{BTreeMap, BTreeSet};

const MAX_DECLARATIONS: usize = 256;
pub(crate) const MAX_LIBRARIES: usize = 16;
pub(crate) const MAX_SOURCE_BYTES: usize = 8 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedDeclaration {
    pub name: String,
    pub ty: Term,
    pub value: Term,
    pub theorem: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedModule {
    pub name: String,
    pub declarations: Vec<CheckedDeclaration>,
}

fn error(node: &Node, msg: &str) -> KernelError {
    KernelError::Invalid(format!("byte {}: {msg}", node.offset))
}
fn resource(message: &str) -> KernelError {
    KernelError::ResourceLimit(message.to_owned())
}
fn named(node: &Node) -> KResult<&str> {
    match &node.kind {
        NodeKind::Atom(name) if valid_name(name) => Ok(name),
        _ => Err(error(node, "expected a valid non-reserved identifier")),
    }
}
fn contextual(err: KernelError, decl: &str, phase: &str) -> KernelError {
    match err {
        KernelError::Invalid(s) => {
            KernelError::Invalid(format!("declaration {decl} ({phase}): {s}"))
        }
        KernelError::ResourceLimit(s) => {
            KernelError::ResourceLimit(format!("declaration {decl} ({phase}): {s}"))
        }
    }
}

struct Declaration<'a> {
    name: &'a str,
    ty: &'a Node,
    value: &'a Node,
    theorem: bool,
}
fn header(node: &Node) -> KResult<Declaration<'_>> {
    let NodeKind::List(parts) = &node.kind else {
        return Err(error(node, "expected a declaration list"));
    };
    let [kind, name, ty, value] = parts.as_slice() else {
        return Err(error(
            node,
            "declaration requires kind, name, explicit type and value",
        ));
    };
    let theorem = match &kind.kind {
        NodeKind::Atom(k) if k == "def" => false,
        NodeKind::Atom(k) if k == "theorem" => true,
        _ => return Err(error(kind, "expected def or theorem")),
    };
    Ok(Declaration {
        name: named(name)?,
        ty,
        value,
        theorem,
    })
}

struct Import<'a> {
    library: &'a str,
    exported: &'a str,
    alias: &'a str,
}

fn import_header(node: &Node) -> KResult<Option<Import<'_>>> {
    if let NodeKind::List(parts) = &node.kind
        && matches!(parts.first().map(|n| &n.kind), Some(NodeKind::Atom(k)) if k == "use")
    {
        let [_, library, exported, alias] = parts.as_slice() else {
            return Err(error(
                node,
                "use requires module, declaration and local alias",
            ));
        };
        return Ok(Some(Import {
            library: named(library)?,
            exported: named(exported)?,
            alias: named(alias)?,
        }));
    }
    Ok(None)
}

fn module_header(root: &Node) -> KResult<(&str, &[Node])> {
    let NodeKind::List(items) = &root.kind else {
        return Err(error(root, "expected a module list"));
    };
    let [kind, name, rest @ ..] = items.as_slice() else {
        return Err(error(root, "expected module name and declarations"));
    };
    if !matches!(&kind.kind, NodeKind::Atom(k) if k == "module") {
        return Err(error(kind, "expected module"));
    }
    let name = named(name)?;
    if rest.is_empty() {
        return Err(error(root, "module must contain at least one declaration"));
    }
    if rest.len() > MAX_DECLARATIONS {
        return Err(resource("module declaration limit (256)"));
    }
    Ok((name, rest))
}

fn parse_source(source: &str, limits: Limits) -> KResult<Node> {
    let _ = Budget::new(limits)?;
    parse_module_tree(
        source,
        Limits {
            steps: limits.steps / 4,
            ..limits
        },
    )
}

/// Owns the sole parsed source tree for one module. Graph names are metadata
/// only; no terms are cloned or admitted during dependency discovery.
struct ModulePlan {
    name: String,
    root: Node,
    dependencies: BTreeSet<String>,
    graph_steps: usize,
}

fn plan_module(source: &str, module_count: usize, limits: Limits) -> KResult<ModulePlan> {
    let root = parse_source(source, limits)?;
    let (name, rest) = module_header(&root)?;
    let name = name.to_owned();
    let mut dependencies = BTreeSet::new();
    for node in rest {
        if let Some(import) = import_header(node)? {
            dependencies.insert(import.library.to_owned());
        }
    }
    // Reserve conservatively for collecting headers and graph validation,
    // plus at most module_count scheduling scans of this module's outgoing
    // dependency set. This is separate from header/elaboration allowances.
    let graph_steps = 8 * rest.len() + (module_count + 1) * (dependencies.len() + 2);
    limits
        .steps
        .checked_sub(limits.steps / 4)
        .and_then(|n| n.checked_sub(16 * rest.len()))
        .and_then(|n| n.checked_sub(graph_steps))
        .ok_or_else(|| resource("module dependency graph work budget"))?;
    Ok(ModulePlan {
        name,
        root,
        dependencies,
        graph_steps,
    })
}

fn check_dependencies(plan: &ModulePlan, libraries: &BTreeMap<String, ModulePlan>) -> KResult<()> {
    for dependency in &plan.dependencies {
        if !libraries.contains_key(dependency) {
            return Err(KernelError::Invalid(format!(
                "module {}: unknown library module {dependency}",
                plan.name
            )));
        }
    }
    Ok(())
}

fn topological_order(libraries: &BTreeMap<String, ModulePlan>) -> KResult<Vec<String>> {
    let mut pending: BTreeSet<_> = libraries.keys().cloned().collect();
    let mut order = Vec::with_capacity(pending.len());
    while !pending.is_empty() {
        // Since the set is sorted, ties are broken by module name, not
        // supply order. All dependency names have been resolved already.
        let ready = pending
            .iter()
            .find(|name| {
                libraries[*name]
                    .dependencies
                    .iter()
                    .all(|d| !pending.contains(d))
            })
            .cloned();
        let Some(ready) = ready else {
            let names: Vec<_> = pending.iter().map(String::as_str).collect();
            return Err(KernelError::Invalid(format!(
                "cyclic library dependencies (remaining: {})",
                names.join(", ")
            )));
        };
        pending.remove(&ready);
        order.push(ready);
    }
    Ok(order)
}

// Recursively charge every retained elaborated node to the module's aggregate
// expansion allowance. The value is counted again when copied to Globals.
// The separate traversal consumes part of the same declaration work budget.
fn count(term: &Term, depth: usize, work: &mut Budget, cap: usize) -> KResult<usize> {
    work.tick(depth)?;
    if cap == 0 {
        return Err(resource("module aggregate expanded term limit"));
    }
    let mut total = 1usize;
    let mut child = |t: &Term| -> KResult<()> {
        total = total
            .checked_add(count(
                t,
                depth + 1,
                work,
                cap.checked_sub(total)
                    .ok_or_else(|| resource("module aggregate expanded term limit"))?,
            )?)
            .ok_or_else(|| resource("module aggregate expanded term limit"))?;
        Ok(())
    };
    match term {
        Term::Var(_)
        | Term::Sort(_)
        | Term::Nat
        | Term::Zero
        | Term::Bool
        | Term::False
        | Term::True
        | Term::Unit
        | Term::Star
        | Term::Empty => {}
        Term::Pi(a, b) | Term::Lam(a, b) | Term::App(a, b) | Term::Sigma(a, b) => {
            child(a)?;
            child(b)?;
        }
        Term::Fst(t) | Term::Snd(t) | Term::Succ(t) => child(t)?,
        Term::Pair {
            sigma,
            first,
            second,
        } => {
            child(sigma)?;
            child(first)?;
            child(second)?;
        }
        Term::NatElim {
            motive,
            base,
            step,
            scrutinee,
        } => {
            child(motive)?;
            child(base)?;
            child(step)?;
            child(scrutinee)?;
        }
        Term::BoolElim {
            motive,
            false_case,
            true_case,
            scrutinee,
        } => {
            child(motive)?;
            child(false_case)?;
            child(true_case)?;
            child(scrutinee)?;
        }
        Term::UnitElim {
            motive,
            star_case,
            scrutinee,
        } => {
            child(motive)?;
            child(star_case)?;
            child(scrutinee)?;
        }
        Term::EmptyElim { motive, scrutinee } => {
            child(motive)?;
            child(scrutinee)?;
        }
        Term::Eq { ty, lhs, rhs } => {
            child(ty)?;
            child(lhs)?;
            child(rhs)?;
        }
        Term::Refl { ty, value } => {
            child(ty)?;
            child(value)?;
        }
        Term::Transport {
            ty,
            from,
            to,
            motive,
            proof,
            value,
        } => {
            child(ty)?;
            child(from)?;
            child(to)?;
            child(motive)?;
            child(proof)?;
            child(value)?;
        }
    }
    Ok(total)
}

/// Parse and check a single closed module. Work allocations are deliberately
/// conservative: the parser receives a quarter of the total step allowance;
/// the remaining budget is split among declarations, each of which budgets
/// independently for both elaborations, aggregate expansion accounting, and
/// the kernel check. Unused quotas are not borrowed by other declarations.
/// This bounds total work without unbounded elaborator/kernel retries.
pub fn check_module(source: &str, limits: Limits) -> KResult<CheckedModule> {
    let root = parse_source(source, limits)?;
    check_parsed(&root, &BTreeMap::new(), limits, 0)
}

/// Check a client with explicitly supplied, independently checked library
/// sources. A client may select a closed declaration with
/// `(use module-name declaration-name local-alias)` before its declarations.
///
/// Every library, including unused declarations, is checked in deterministic
/// dependency order, with only explicitly selected aliases in scope. No
/// caller-supplied checked term or filesystem path can enter the environment.
/// Work and retained nodes are divided among all sources, including the
/// client. Import copies additionally count against the client's budget.
pub fn check_module_with_libraries(
    source: &str,
    libraries: &[&str],
    limits: Limits,
) -> KResult<CheckedModule> {
    let _ = Budget::new(limits)?;
    if libraries.len() > MAX_LIBRARIES {
        return Err(resource("module library limit (16)"));
    }
    let bytes = libraries.iter().try_fold(source.len(), |sum, library| {
        sum.checked_add(library.len())
            .ok_or_else(|| resource("combined source byte limit"))
    })?;
    if bytes > MAX_SOURCE_BYTES {
        return Err(resource("combined source byte limit"));
    }
    if libraries.is_empty() {
        return check_module(source, limits);
    }
    let share = libraries.len() + 1;
    let per_module = Limits {
        steps: limits.steps / share,
        max_nodes: limits.max_nodes / share,
        ..limits
    };
    let mut plans = BTreeMap::new();
    for text in libraries {
        let plan = plan_module(text, share, per_module)?;
        if plans.contains_key(&plan.name) {
            return Err(KernelError::Invalid(format!(
                "duplicate library module {}",
                plan.name
            )));
        }
        plans.insert(plan.name.clone(), plan);
    }
    let client = plan_module(source, share, per_module)?;
    if plans.contains_key(&client.name) {
        return Err(KernelError::Invalid(format!(
            "client duplicates library module {}",
            client.name
        )));
    }
    for plan in plans.values() {
        check_dependencies(plan, &plans)?;
    }
    check_dependencies(&client, &plans)?;
    let order = topological_order(&plans)?;
    let mut checked = BTreeMap::new();
    for name in order {
        let plan = plans
            .remove(&name)
            .ok_or_else(|| KernelError::Invalid("inconsistent library dependency order".into()))?;
        let module = check_parsed(&plan.root, &checked, per_module, plan.graph_steps)?;
        checked.insert(name, module);
    }
    check_parsed(&client.root, &checked, per_module, client.graph_steps)
}

fn check_parsed(
    root: &Node,
    libraries: &BTreeMap<String, CheckedModule>,
    limits: Limits,
    graph_steps: usize,
) -> KResult<CheckedModule> {
    let (name, rest) = module_header(root)?;
    let name = name.to_owned();
    let mut declarations = Vec::with_capacity(rest.len());
    let mut imports = Vec::new();
    let mut seen = BTreeSet::new();
    for node in rest {
        if let Some(Import {
            library,
            exported,
            alias,
        }) = import_header(node)?
        {
            if !declarations.is_empty() {
                return Err(error(
                    node,
                    "use declarations must precede ordinary declarations",
                ));
            }
            if !seen.insert(alias) {
                return Err(error(node, &format!("duplicate declaration {alias}")));
            }
            imports.push((node, library, exported, alias));
            continue;
        }
        let d = header(node)?;
        if !seen.insert(d.name) {
            return Err(error(node, &format!("duplicate declaration {}", d.name)));
        }
        declarations.push(d);
    }
    if declarations.is_empty() {
        return Err(error(root, "module must contain at least one declaration"));
    }
    // Reserve fixed overhead for ordering/validating headers; all expensive
    // traversals below have explicit subbudgets.
    let available = limits
        .steps
        .checked_sub(limits.steps / 4)
        .and_then(|n| n.checked_sub(16 * rest.len()))
        .and_then(|n| n.checked_sub(graph_steps))
        .ok_or_else(|| resource("module work budget"))?;
    let quota = available / rest.len();
    let elab_steps = quota / 8;
    let count_steps = quota / 8;
    let check_steps = quota - 2 * elab_steps - count_steps;

    let mut globals = Globals::new();
    let mut remaining_nodes = limits.max_nodes;
    for (node, library, exported, alias) in imports {
        // The independently checked library retains its own copy. Charge
        // every imported node (and the clone) to the client before exposing it.
        let mut work = Budget::new(Limits {
            steps: quota,
            ..limits
        })?;
        let module = libraries
            .get(library)
            .ok_or_else(|| error(node, &format!("unknown library module {library}")))?;
        let mut value = None;
        for declaration in &module.declarations {
            work.tick(0)
                .map_err(|e| contextual(e, alias, "library lookup"))?;
            if declaration.name == exported {
                value = Some(&declaration.value);
                break;
            }
        }
        let value = value.ok_or_else(|| {
            error(
                node,
                &format!("unknown declaration {exported} in library {library}"),
            )
        })?;
        let nodes = count(value, 0, &mut work, remaining_nodes)
            .map_err(|e| contextual(e, alias, "library import"))?;
        remaining_nodes -= nodes;
        for _ in 0..nodes {
            work.tick(0)
                .map_err(|e| contextual(e, alias, "library import copy"))?;
        }
        globals.insert(alias.to_owned(), value.clone());
    }
    let mut checked = Vec::with_capacity(declarations.len());
    for d in declarations {
        let map = |e, p| contextual(e, d.name, p);
        let mut work = Budget::new(Limits {
            steps: count_steps,
            ..limits
        })?;
        let ty = elaborate(
            d.ty,
            &globals,
            Limits {
                steps: elab_steps,
                max_nodes: remaining_nodes,
                ..limits
            },
        )
        .map_err(|e| map(e, "type elaboration"))?;
        let ty_nodes =
            count(&ty, 0, &mut work, remaining_nodes).map_err(|e| map(e, "aggregate expansion"))?;
        remaining_nodes -= ty_nodes;
        // The value remains in CheckedDeclaration and is also cloned into
        // Globals. Reserve both before allocating the second copy.
        let value = elaborate(
            d.value,
            &globals,
            Limits {
                steps: elab_steps,
                max_nodes: remaining_nodes / 2,
                ..limits
            },
        )
        .map_err(|e| map(e, "value elaboration"))?;
        let value_nodes = count(&value, 0, &mut work, remaining_nodes / 2)
            .map_err(|e| map(e, "aggregate expansion"))?;
        let retained = value_nodes
            .checked_mul(2)
            .ok_or_else(|| resource("module aggregate expanded term limit"))?;
        remaining_nodes -= retained;
        // No value may be available as a global until both its declared type
        // and proof term are admitted by the closed kernel.
        check_closed(
            &value,
            &ty,
            Limits {
                steps: check_steps,
                ..limits
            },
        )
        .map_err(|e| map(e, "kernel check"))?;
        for _ in 0..value_nodes {
            work.tick(0)
                .map_err(|e| map(e, "environment copy budget"))?;
        }
        globals.insert(d.name.to_owned(), value.clone());
        checked.push(CheckedDeclaration {
            name: d.name.to_owned(),
            ty,
            value,
            theorem: d.theorem,
        });
    }
    Ok(CheckedModule {
        name,
        declarations: checked,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn check(s: &str) -> KResult<CheckedModule> {
        check_module(s, Limits::default())
    }
    #[test]
    fn definitions_and_theorems_are_checked_then_available() {
        let m=check("(module basics (def id (pi A (sort 0) (pi x A A)) (lam A (sort 0) (lam x A x))) (theorem idZero (eq nat (app (app id nat) zero) zero) (refl nat zero)))").unwrap();
        assert_eq!(m.name, "basics");
        assert_eq!(m.declarations.len(), 2);
        assert!(!m.declarations[0].theorem);
        assert!(m.declarations[1].theorem);
        for d in m.declarations {
            check_closed(&d.value, &d.ty, Limits::default()).unwrap();
        }
    }
    #[test]
    fn declarations_are_closed_sequential_and_cannot_assume_names() {
        for s in [
            "(module m (def a nat a))",
            "(module m (def a nat b) (def b nat zero))",
            "(module m (def a nat zero) (def a nat zero))",
            "(module m (theorem bad (eq nat (succ zero) zero) (refl nat zero)) (def use nat bad))",
            "(module m (def var nat zero))",
        ] {
            assert!(check(s).is_err(), "{s}");
        }
    }
    #[test]
    fn malformed_or_empty_module_is_invalid() {
        for s in [
            "(module m)",
            "(module m (def a nat))",
            "(module m (axiom a nat zero))",
            "(module 1 (def x nat zero))",
            "(def m nat zero)",
            "(module m (theorem x nat zero zero))",
            "(module m (def pi nat zero))",
        ] {
            assert!(matches!(check(s), Err(KernelError::Invalid(_))), "{s}");
        }
    }
    #[test]
    fn global_expansion_respects_binder_shadowing() {
        let m=check("(module m (def n nat (succ zero)) (def f (pi n nat nat) (lam n nat n)) (theorem ok (eq nat (app f zero) zero) (refl nat zero)))").unwrap();
        assert_eq!(
            m.declarations[1].value,
            Term::Lam(Box::new(Term::Nat), Box::new(Term::Var(0)))
        );
        assert!(check("(module m (def n nat (succ zero)) (def f (pi n nat nat) (lam n nat n)) (theorem bad (eq nat (app f zero) n) (refl nat zero)))").is_err());
    }
    #[test]
    fn failure_context_preserves_error_class_and_decl_name() {
        let err = check("(module m (def a nat zero) (theorem bad nat nat))").unwrap_err();
        assert!(
            matches!(err,KernelError::Invalid(msg) if msg.contains("declaration bad") && msg.contains("kernel check"))
        );
        let err = check("(module m (def missing nat unknown))").unwrap_err();
        assert!(
            matches!(err,KernelError::Invalid(msg) if msg.contains("declaration missing") && msg.contains("value elaboration"))
        );
    }
    #[test]
    fn cumulative_expansion_budget_counts_previously_retained_values() {
        // Each declaration is individually within a modest shape limit.
        // Expanding earlier closed globals makes their accumulated storage
        // exceed the aggregate module limit nonetheless.
        let mut source = String::from("(module compact (def x0 nat (succ (succ (succ zero))))");
        for i in 1..16 {
            source += &format!(" (def x{i} nat (succ x{}))", i - 1);
        }
        source.push(')');
        assert!(check(&source).is_ok());
        let limits = Limits {
            max_nodes: 150,
            ..Limits::default()
        };
        assert!(matches!(
            check_module(&source, limits),
            Err(KernelError::ResourceLimit(msg)) if msg.contains("declaration") && (msg.contains("expansion")||msg.contains("elaboration"))
        ));
    }
    #[test]
    fn declaration_cap_and_total_fuel_are_enforced() {
        let mut source = String::from("(module tooMany");
        for i in 0..257 {
            source += &format!(" (def d{i} nat zero)");
        }
        source.push(')');
        assert!(matches!(check(&source), Err(KernelError::ResourceLimit(_))));
        let limits = Limits {
            steps: 100,
            ..Limits::default()
        };
        assert!(matches!(
            check_module(
                "(module m (def a nat zero) (def b nat a) (def c nat b))",
                limits
            ),
            Err(KernelError::ResourceLimit(_))
        ));
    }
    #[test]
    fn checked_theorem_can_be_reused_in_dependent_type_and_proof() {
        let src = "(module example
          (def id (pi A (sort 0) (pi x A A)) (lam A (sort 0) (lam x A x)))
          (theorem idZero (eq nat (app (app id nat) zero) zero) (refl nat zero))
          (theorem reuse (eq nat zero zero) idZero)
          (def underBinder (pi outer nat (eq nat zero zero)) (lam outer nat reuse))
          (theorem again (eq nat zero zero) (app underBinder (succ zero))))";
        let m = check(src).unwrap();
        assert_eq!(m.declarations.len(), 5);
        for d in m.declarations {
            check_closed(&d.value, &d.ty, Limits::default()).unwrap();
        }
    }
}
