//! Calls use copied scalars and a fresh destination local. A separate global
//! DAG check rejects even unreachable recursive call sites before admission.
use super::*;

pub(super) fn scalar(ty: &ast::Type) -> Option<Ty> {
    match ty {
        ast::Type::I64 => Some(Ty::I64),
        ast::Type::U64 => Some(Ty::U64),
        ast::Type::Bool => Some(Ty::Bool),
        _ => None,
    }
}

impl Builder<'_> {
    pub(super) fn call(
        &mut self,
        name: &str,
        args: &[ast::Expr],
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        if mode != Mode::Runtime {
            return Err(error(
                span,
                "calls are not supported in pure specifications",
            ));
        }
        if name == "main" {
            return Err(error(
                span,
                "main is the process entrypoint and cannot be called",
            ));
        }
        if name == self.f.name {
            return Err(error(span, "recursive calls are not supported"));
        }
        let f = self.declarations.get(name).ok_or_else(|| {
            error(
                span,
                format!("unknown function '{name}' (external calls are not supported)"),
            )
        })?;
        if !f.total {
            return Err(error(
                span,
                format!("callee '{name}' must be explicitly #[total]"),
            ));
        }
        if !f.generics.is_empty() {
            return Err(error(span, "generic calls are not supported"));
        }
        let ret = scalar(&f.ret)
            .ok_or_else(|| error(span, "callee result must be scalar i64, u64 or bool"))?;
        if args.len() != f.params.len() {
            return Err(error(
                span,
                format!(
                    "callee '{name}' expects {} arguments, found {}",
                    f.params.len(),
                    args.len()
                ),
            ));
        }
        let params = f
            .params
            .iter()
            .map(|p| {
                if p.mutable {
                    return Err(error(
                        span,
                        format!("callee parameter '{}' must be immutable", p.name),
                    ));
                }
                scalar(&p.ty).ok_or_else(|| {
                    error(
                        span,
                        format!(
                            "callee parameter '{}' must be scalar i64, u64 or bool",
                            p.name
                        ),
                    )
                })
            })
            .collect::<R<Vec<_>>>()?;
        let mut values = Vec::with_capacity(args.len());
        // Exactly one materialization per argument before evaluating the
        // next argument. Scalar copying ensures no caller state aliases the
        // callee, even if a scalar was read through a lexical loan.
        for (arg, t) in args.iter().zip(params) {
            let v = self.expr(arg, Some(&t), mode)?;
            values.push(self.materialize(v));
        }
        let dest = self.reserve(format!("$call{}", self.f.locals.len()), ret, false);
        self.emit(Statement::Call {
            dest,
            function: name.to_owned(),
            args: values,
        });
        Ok(self.local(dest))
    }
}

pub(super) fn acyclic(
    functions: &[Function],
    declarations: &BTreeMap<&str, &ast::Function>,
) -> Result<(), Vec<Diagnostic>> {
    // Remove leaves and notify their callers. If any nodes remain, they
    // either lie on a cycle or depend on one. No recursive traversal of the
    // user-controlled call graph; no call edge is ignored based on reachability.
    let mut degree = BTreeMap::<&str, usize>::new();
    let mut callers = BTreeMap::<&str, Vec<&str>>::new();
    for f in functions {
        let edges = f
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| {
                if let Statement::Call { function, .. } = s {
                    Some(function.as_str())
                } else {
                    None
                }
            })
            .collect::<BTreeSet<_>>();
        degree.insert(&f.name, edges.len());
        for callee in edges {
            callers.entry(callee).or_default().push(&f.name);
        }
    }
    let mut queue = degree
        .iter()
        .filter_map(|(&name, &n)| (n == 0).then_some(name))
        .collect::<Vec<_>>();
    while let Some(callee) = queue.pop() {
        if let Some(users) = callers.get(callee) {
            for name in users {
                let n = degree.get_mut(name).expect("known caller");
                *n -= 1;
                if *n == 0 {
                    queue.push(name);
                }
            }
        }
    }
    let errors = degree
        .into_iter()
        .filter(|&(_, n)| n != 0)
        .map(|(name, _)| {
            error(
                declarations[name].span,
                format!("function '{name}' participates in or depends on a recursive call cycle"),
            )
        })
        .collect::<Vec<_>>();
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
