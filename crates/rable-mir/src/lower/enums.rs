//! Unit nominal enums and exhaustive source-order matching. Tags are private
//! typed enum constructors rather than arbitrary integer values.
use super::*;

const MAX_VARIANTS: usize = 16;
const MAX_NOMINALS: usize = 1024;
pub(super) fn collect(
    items: &[ast::EnumDecl],
    functions: &BTreeMap<&str, &ast::Function>,
    nominals: &mut Nominals,
) -> Result<(), Vec<Diagnostic>> {
    if items.len() > MAX_NOMINALS.saturating_sub(nominals.len()) {
        return Err(vec![error(
            items[MAX_NOMINALS.saturating_sub(nominals.len())].span,
            format!("nominal declaration limit {MAX_NOMINALS} exceeded"),
        )]);
    }
    let mut names = BTreeSet::new();
    let mut errors = vec![];
    for item in items {
        if !names.insert(&item.name)
            || nominals.contains_key(&item.name)
            || functions.contains_key(item.name.as_str())
        {
            errors.push(error(
                item.span,
                format!("duplicate or conflicting enum name '{}'", item.name),
            ));
            continue;
        }
        match layout(item) {
            Ok(t) => {
                nominals.insert(item.name.clone(), t);
            }
            Err(e) => errors.push(e),
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
fn layout(item: &ast::EnumDecl) -> R<Ty> {
    if !item.generics.is_empty() {
        return Err(error(item.span, "generic enums are not supported"));
    }
    if !(1..=MAX_VARIANTS).contains(&item.variants.len()) {
        return Err(error(
            item.span,
            format!("enum requires 1..={MAX_VARIANTS} unit variants"),
        ));
    }
    let mut names = BTreeSet::new();
    let mut variants = Vec::with_capacity(item.variants.len());
    for (name, payload) in &item.variants {
        if !names.insert(name) {
            return Err(error(item.span, format!("duplicate enum variant '{name}'")));
        }
        if !payload.is_empty() {
            return Err(error(
                item.span,
                format!("payload-bearing enum variant '{name}' is not supported"),
            ));
        }
        variants.push(name.clone());
    }
    Ok(Ty::Enum {
        name: item.name.clone(),
        variants,
    })
}
impl Builder<'_> {
    pub(super) fn enum_variant(&self, name: &str, variant: &str, span: Span) -> R<Expr> {
        let t = self
            .nominals
            .get(name)
            .cloned()
            .ok_or_else(|| error(span, format!("unknown enum '{name}'")))?;
        let Ty::Enum { variants, .. } = &t else {
            return Err(error(span, format!("nominal type '{name}' is not an enum")));
        };
        let index = variants.iter().position(|v| v == variant).ok_or_else(|| {
            error(
                span,
                format!("unknown variant '{variant}' of enum '{name}'"),
            )
        })?;
        Ok(Expr {
            ty: t,
            kind: ExprKind::EnumVariant(index),
        })
    }
    pub(super) fn match_statement(
        &mut self,
        scrutinee: &ast::Expr,
        arms: &[ast::MatchArm],
        span: Span,
    ) -> R<()> {
        let value = self.expr(scrutinee, None, Mode::Runtime)?;
        let Ty::Enum { name, variants } = &value.ty else {
            return Err(error(scrutinee.span, "match scrutinee must be an enum"));
        };
        let mut seen = BTreeSet::new();
        // Validate the complete pattern partition before lowering any arm.
        for a in arms {
            if &a.enum_name != name {
                return Err(error(
                    a.span,
                    format!("match arm uses '{}', expected enum '{name}'", a.enum_name),
                ));
            }
            if !variants.contains(&a.variant) {
                return Err(error(
                    a.span,
                    format!("unknown match variant '{}'", a.variant),
                ));
            }
            if !seen.insert(&a.variant) {
                return Err(error(
                    a.span,
                    format!("duplicate match variant '{}'", a.variant),
                ));
            }
        }
        if let Some(missing) = variants.iter().find(|v| !seen.contains(v)) {
            return Err(error(
                span,
                format!("nonexhaustive match, missing variant '{missing}'"),
            ));
        }
        let scrutinee = self.materialize(value);
        let mut live_ends = Vec::new();
        for a in arms {
            let tag = self.enum_variant(&a.enum_name, &a.variant, a.span)?;
            let condition = binary(BinOp::Eq, scrutinee.clone(), tag, Ty::Bool);
            let arm = self.block();
            let next = self.block();
            self.finish(Terminator::Branch {
                condition,
                then_block: arm,
                else_block: next,
            });
            self.current = Some(arm);
            self.body(&a.body)?;
            if let Some(end) = self.current {
                live_ends.push(end);
            }
            self.current = Some(next);
        }
        // Exactly the finite nominal variant set was matched; any tag that
        // misses all comparisons is impossible under the declared domain.
        // Keep the false fallback as a trapping Unreachable terminator, not
        // an assertion check ID that could be skipped on an infeasible path.
        self.finish(Terminator::Unreachable);
        if !live_ends.is_empty() {
            let join = self.block();
            for id in live_ends {
                self.f.blocks[id].terminator = Terminator::Goto(join);
            }
            self.current = Some(join);
        }
        Ok(())
    }
}
