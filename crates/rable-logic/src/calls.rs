//! Validate the closed call graph and compute a deterministic dependency order.
//! All syntactic call edges participate, even those later proved unreachable.
use crate::{Finding, Verdict};
use rable_mir::{Function, Place, Program, Statement, Ty};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Graph<'a> {
    functions: BTreeMap<&'a str, &'a Function>,
    deps: BTreeMap<&'a str, BTreeSet<&'a str>>,
    pub order: Vec<&'a Function>,
}

pub(super) fn scalar(ty: &Ty) -> bool {
    matches!(ty, Ty::I64 | Ty::U64 | Ty::Bool)
}
fn unknown(function: &str, obligation: impl Into<String>) -> Finding {
    Finding {
        function: function.to_owned(),
        obligation: obligation.into(),
        verdict: Verdict::Unknown,
        counterexample: vec![],
    }
}
impl<'a> Graph<'a> {
    pub fn build(program: &'a Program) -> Result<Self, Finding> {
        if program.functions.is_empty() {
            return Err(unknown("", "empty program"));
        }
        if program.functions.len() > 512 {
            return Err(unknown("", "function count limit exceeded"));
        }
        let mut graph = Self {
            functions: BTreeMap::new(),
            deps: BTreeMap::new(),
            order: vec![],
        };
        for f in &program.functions {
            if graph.functions.insert(&f.name, f).is_some() {
                return Err(unknown(&f.name, "duplicate function name"));
            }
        }
        let mut called = BTreeSet::new();
        for f in &program.functions {
            let mut deps = BTreeSet::new();
            for block in &f.blocks {
                for s in &block.statements {
                    let Statement::Call {
                        dest,
                        function,
                        args,
                    } = s
                    else {
                        continue;
                    };
                    let callee = graph
                        .functions
                        .get(function.as_str())
                        .ok_or_else(|| unknown(&f.name, format!("unknown callee {function}")))?;
                    if function == "main" {
                        return Err(unknown(&f.name, "calls to main are forbidden"));
                    }
                    if !callee.total {
                        return Err(unknown(
                            &f.name,
                            format!("callee {function} must be explicitly total"),
                        ));
                    }
                    if !scalar(&callee.ret) {
                        return Err(unknown(
                            &f.name,
                            format!("callee {function} must have scalar result"),
                        ));
                    }
                    if f.locals.get(*dest).is_none_or(|d| d.ty != callee.ret) {
                        return Err(unknown(
                            &f.name,
                            format!("call {function}: invalid destination type"),
                        ));
                    }
                    if args.len() != callee.params.len() {
                        return Err(unknown(&f.name, format!("call {function}: arity mismatch")));
                    }
                    for (&p, arg) in callee.params.iter().zip(args) {
                        if callee
                            .locals
                            .get(p)
                            .is_none_or(|l| !scalar(&l.ty) || l.ty != arg.ty || l.mutable)
                        {
                            return Err(unknown(
                                &f.name,
                                format!(
                                    "call {function}: arguments must match immutable scalar parameters"
                                ),
                            ));
                        }
                    }
                    deps.insert(callee.name.as_str());
                    called.insert(callee.name.as_str());
                }
            }
            graph.deps.insert(f.name.as_str(), deps);
        }
        // An immutable-parameter declaration alone is not sufficient for MIR
        // constructed by clients. Reject every write to parameter places.
        for name in called {
            let f = graph.functions[name];
            for block in &f.blocks {
                for s in &block.statements {
                    let dest = match s {
                        Statement::Assign {
                            place: Place::Local(l) | Place::Index { local: l, .. },
                            ..
                        } => Some(*l),
                        Statement::Call { dest, .. } => Some(*dest),
                        Statement::Check { .. } => None,
                    };
                    if dest.is_some_and(|id| f.params.contains(&id)) {
                        return Err(unknown(name, "callable helper writes its parameter"));
                    }
                }
            }
        }
        // Kahn-style elimination in source order; no recursion or stack growth.
        let mut done = BTreeSet::new();
        while graph.order.len() != program.functions.len() {
            let previous = graph.order.len();
            for f in &program.functions {
                if !done.contains(f.name.as_str()) && graph.deps[f.name.as_str()].is_subset(&done) {
                    done.insert(f.name.as_str());
                    graph.order.push(f);
                }
            }
            if previous == graph.order.len() {
                let name = program
                    .functions
                    .iter()
                    .find(|f| !done.contains(f.name.as_str()))
                    .map(|f| f.name.as_str())
                    .unwrap_or("");
                return Err(unknown(name, "recursive call graph is unsupported"));
            }
        }
        Ok(graph)
    }
    pub fn callee(&self, name: &str) -> Option<&'a Function> {
        self.functions.get(name).copied()
    }
    pub fn dependencies(&self, name: &str) -> &BTreeSet<&'a str> {
        &self.deps[name]
    }
}
