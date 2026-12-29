//! Independent validation of private finite-width single-main emission.
//! Expected guard identities/operations are projected from original MIR,
//! not from lowering or assembler action lists. All ELF is decoded as data.
use super::width_emit::WidthEmission;
use super::width_lower::GuardSite;
use super::word_width::WordKind;
use rable_logic::VerifiedProgram;
use rable_mir::{BinOp, CheckKind, Expr, ExprKind, Statement, Terminator, Ty, UnOp};
use rable_semantics::check_selected_o0_width_guards;
use rable_semantics::{
    ElfObservation, Outcome, Value, WidthGuardKind, WidthGuardPlan, WidthGuardRegion,
    check_closed_o0_width_guards, compare_model_return, execute, model_linux_elf,
};
use std::collections::BTreeMap;
const TEXT: usize = 193;
const FUEL: u64 = 100_000;

fn bounds(t: &Ty) -> Result<(i128, i128), String> {
    t.integer_bounds()
        .ok_or("width guard expected integer sort".into())
}
pub(super) fn expected_guard(e: &Expr) -> Result<Option<(CheckKind, WidthGuardKind)>, String> {
    use WidthGuardKind::*;
    let (check, g) = match &e.kind {
        ExprKind::Binary(op, a, _) => match op {
            BinOp::Add => (CheckKind::Overflow, Add),
            BinOp::Sub => (CheckKind::Overflow, Sub),
            BinOp::Mul => (CheckKind::Overflow, Mul),
            BinOp::Div | BinOp::Rem => (
                CheckKind::Division,
                Division {
                    signed: a.ty.is_signed_integer(),
                    min: bounds(&a.ty)?.0 as u64,
                    remainder: *op == BinOp::Rem,
                },
            ),
            BinOp::Shl | BinOp::Shr => (
                CheckKind::Shift,
                Shift {
                    bits: a.ty.integer_width().ok_or("width shift type missing")?,
                    left: *op == BinOp::Shl,
                    signed: a.ty.is_signed_integer(),
                },
            ),
            _ => return Ok(None),
        },
        ExprKind::Unary(UnOp::Neg, a) => (
            CheckKind::Overflow,
            Neg {
                min: bounds(&a.ty)?.0 as u64,
            },
        ),
        ExprKind::Cast(a) => {
            let (lo, hi) = bounds(&a.ty)?;
            let (min, max) = bounds(&e.ty)?;
            (
                CheckKind::Overflow,
                Cast {
                    source_signed: a.ty.is_signed_integer(),
                    lower: (min > lo).then_some(min as u64),
                    upper: (max < hi).then_some(max as u64),
                },
            )
        }
        _ => return Ok(None),
    };
    Ok(Some((check, g)))
}
pub(super) fn guard_witness(
    proof: &VerifiedProgram,
    emission: &WidthEmission,
) -> Result<WidthGuardPlan, String> {
    let [f] = proof.program().functions.as_slice() else {
        return Err("width original root is not closed single function".into());
    };
    if f.name != "main" || !f.params.is_empty() {
        return Err("width ordinary entry differs".into());
    }
    guard_witness_for(proof, emission, f)
}
fn guard_witness_for(
    proof: &VerifiedProgram,
    emission: &WidthEmission,
    f: &rable_mir::Function,
) -> Result<WidthGuardPlan, String> {
    if !f.verified
        || !f.total
        || f.entry >= f.blocks.len()
        || f.requires
            .iter()
            .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
        || f.blocks.len() != emission.block_offsets.len()
        || WordKind::from_ty(&f.ret).map_err(|why| format!("width original result: {why:?}"))?
            != emission.result
        || (emission.frame_bytes as usize) < f.locals.len() * 8
    {
        return Err("width original root/result/frame differs".into());
    }
    let mut checks = BTreeMap::new();
    let mut guards = BTreeMap::new();
    let mut discover = |site: Option<GuardSite>, expr: &Expr| -> Result<(), String> {
        if let Some((check, g)) = expected_guard(expr)? {
            let site = site.ok_or("guarded original expression lacks adjacent source check")?;
            if site.kind != check
                || guards
                    .insert((site.block, site.statement), (site, g))
                    .is_some()
            {
                return Err("original guard kind/identity reused or differs".into());
            }
        }
        Ok(())
    };
    for (block, b) in f.blocks.iter().enumerate() {
        let at = emission.block_offsets[block];
        if proof.block_unreachable(&f.name, block) {
            if emission.bytes.get(at..at.saturating_add(2)) != Some(&[0x0f, 0x0b][..]) {
                return Err("width proof-excluded source block must emit exact UD2".into());
            }
            continue;
        }
        let mut adjacent = None;
        for (statement, s) in b.statements.iter().enumerate() {
            match s {
                Statement::Check { id, kind, .. } => {
                    let site = GuardSite {
                        block,
                        statement,
                        id: *id,
                        kind: *kind,
                    };
                    if !proof.check_proved(&f.name, *id)
                        || checks.insert((block, statement), site).is_some()
                    {
                        return Err("width original check missing exact proof".into());
                    }
                    adjacent = Some(site);
                }
                Statement::Assign { value, .. } => discover(adjacent.take(), value)?,
                Statement::Call { .. } => return Err("width original calls not admitted".into()),
            }
        }
        match &b.terminator {
            Terminator::Return(e) | Terminator::Branch { condition: e, .. } => {
                discover(adjacent.take(), e)?
            }
            _ => {}
        }
    }
    let mut blocks = emission.block_offsets.clone();
    blocks.push(emission.trap_offset.unwrap_or(emission.bytes.len()));
    if blocks.windows(2).any(|p| p[0] >= p[1])
        || blocks.last().is_none_or(|&n| n > emission.bytes.len())
    {
        return Err("width block witness order/extent differs".into());
    }
    let mut machine_checks = BTreeMap::new();
    for c in &emission.check_sites {
        let key = (c.site.block, c.site.statement);
        if checks.remove(&key) != Some(c.site)
            || c.offset < blocks[c.site.block]
            || c.offset > blocks[c.site.block + 1]
            || machine_checks.insert(key, c.offset).is_some()
        {
            return Err("width check-site metadata differs from exact original statement".into());
        }
    }
    if !checks.is_empty() {
        return Err("width exact original check not represented".into());
    }
    let mut regions = vec![];
    for g in &emission.guards {
        let key = (g.site.block, g.site.statement);
        let (site, kind) = guards
            .remove(&key)
            .ok_or("width extra guarded machine action")?;
        let runtime = match kind {
            WidthGuardKind::Add | WidthGuardKind::Sub | WidthGuardKind::Mul => false,
            WidthGuardKind::Cast { lower, upper, .. } => lower.is_some() || upper.is_some(),
            _ => true,
        };
        if g.site != site
            || g.machine_guard != runtime
            || g.start < blocks[g.site.block]
            || g.end > blocks[g.site.block + 1]
            || g.start > g.end
            || machine_checks.get(&key).is_none_or(|&at| at > g.start)
        {
            return Err(
                "width guarded action metadata not exact adjacent original source check".into(),
            );
        }
        regions.push(WidthGuardRegion {
            start: g.start,
            end: g.end,
            kind,
        });
    }
    if !guards.is_empty() {
        return Err("width original guarded operation has no actual region".into());
    }
    Ok(WidthGuardPlan {
        frame_bytes: emission.frame_bytes as usize,
        block_offsets: emission.block_offsets.clone(),
        trap_offset: emission.trap_offset,
        guards: regions,
    })
}

// Deliberately independent canonical source-word oracle: no normalization of
// an observed word, and no use of emitter's Width/WordKind arithmetic.
fn canonical_return(value: &Value) -> Result<u64, String> {
    Ok(match value {
        Value::I8(v) => *v as u64,
        Value::I16(v) => *v as u64,
        Value::I32(v) => *v as u64,
        Value::I64(v) => *v as u64,
        Value::U8(v) => u64::from(*v),
        Value::U16(v) => u64::from(*v),
        Value::U32(v) => u64::from(*v),
        Value::U64(v) => *v,
        Value::Bool(v) => u64::from(*v),
        _ => return Err("width original did not return admitted scalar".into()),
    })
}
fn compare_image(
    proof: &VerifiedProgram,
    bytes: &[u8],
    plan: &WidthGuardPlan,
) -> Result<ElfObservation, String> {
    check_closed_o0_width_guards(bytes, plan)?;
    let original = execute(proof.program(), "main", &[], FUEL);
    let Outcome::Returned(ref value) = original else {
        return Err("width original source did not return (inconclusive)".into());
    };
    let expected = canonical_return(value)?;
    let actual = model_linux_elf(bytes, FUEL)?;
    compare_model_return(&original, &actual)?;
    if actual.exit_arg != expected || actual.exit != expected as u8 {
        return Err("width full canonical source/native word differs".into());
    }
    Ok(actual)
}
/// Private validation seam. The enclosing artifact must bind exact original
/// verified MIR and immutable emitted text before using this observation.
pub(super) fn validate_emission(
    proof: &VerifiedProgram,
    bytes: &[u8],
    emission: &WidthEmission,
) -> Result<ElfObservation, String> {
    if bytes.get(TEXT..) != Some(emission.bytes.as_slice()) {
        return Err("width retained ELF/emission bytes differ".into());
    }
    let plan = guard_witness(proof, emission)?;
    compare_image(proof, bytes, &plan)
}

/// Verify the actual extracted selected width body using independent source
/// checks and exact static ingress witness. This canonical ELF is only a
/// data envelope for decoder inspection: no function/host invocation.
pub(super) fn validate_selected_body(
    proof: &VerifiedProgram,
    entry: &str,
    emission: &WidthEmission,
    actual: &[u8],
) -> Result<(), String> {
    let f = rable_mir::freestanding_scalar_entry(proof.program(), entry)?;
    if actual != emission.bytes {
        return Err("selected width actual object body differs".into());
    }
    let plan = guard_witness_for(proof, emission, f)?;
    let image = super::image(&super::Text::new(actual.to_vec(), 0)?)?;
    check_selected_o0_width_guards(&image, &plan, &f.params)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::o0::{Text, image, width_emit::emit_width};
    use std::{fs, os::unix::fs::PermissionsExt};
    fn maybe_proof(src: &str) -> Option<VerifiedProgram> {
        let ast = rable_syntax::parse(src).ok()?;
        let mir = rable_mir::lower(&ast).ok()?;
        rable_logic::verify(&mir).verified
    }
    fn proof(src: &str) -> VerifiedProgram {
        maybe_proof(src).unwrap_or_else(|| panic!("fixed width original rejected: {src}"))
    }
    fn candidate(p: &VerifiedProgram) -> (WidthEmission, Vec<u8>) {
        let e = emit_width(p).unwrap();
        let elf = image(&Text::new(e.bytes.clone(), 0).unwrap()).unwrap();
        (e, elf)
    }
    fn baseline(p: &VerifiedProgram, want: u64) -> ElfObservation {
        let dir = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .unwrap();
        let path = dir.path().join("width-baseline-model-only");
        crate::emit_elf(p, &path).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
        let bytes = fs::read(&path).unwrap();
        let actual = model_linux_elf(&bytes, FUEL).unwrap();
        assert_eq!((actual.exit_arg, actual.exit), (want, want as u8));
        assert_eq!(fs::read(path).unwrap(), bytes);
        actual
    }
    fn accepted(source: &str, want: u64) {
        let p = proof(source);
        let (e, elf) = candidate(&p);
        let a = validate_emission(&p, &elf, &e).unwrap_or_else(|why| panic!("{source}: {why}"));
        assert_eq!((a.exit_arg, a.exit), (want, want as u8), "{source}");
        let old = baseline(&p, want);
        assert_eq!((a.exit_arg, a.exit), (old.exit_arg, old.exit));
    }
    #[test]
    fn all_eight_widths_and_bool_canonical_endpoints_match_source_and_old_backend() {
        let literals = [
            ("i8", "-128", (-128i64) as u64),
            ("i8", "127", 127),
            ("i16", "-32768", (-32768i64) as u64),
            ("i16", "32767", 32767),
            ("i32", "-2147483648", (-2147483648i64) as u64),
            ("i32", "2147483647", 2147483647),
            ("i64", "-9223372036854775808", i64::MIN as u64),
            ("i64", "9223372036854775807", i64::MAX as u64),
            ("u8", "255", 255),
            ("u16", "65535", 65535),
            ("u32", "4294967295", u32::MAX as u64),
            ("u64", "18446744073709551615", u64::MAX),
        ];
        for (ty, lit, want) in literals {
            accepted(
                &format!(
                    "#[verified] #[total] fn main()->{ty} ensures{{result=={lit}}}{{return {lit};}}"
                ),
                want,
            );
        }
        accepted(
            "#[verified] #[total] fn main()->bool ensures{result==true}{return true;}",
            1,
        );
        accepted(
            "#[verified] #[total] fn main()->bool ensures{result==false}{return false;}",
            0,
        );
    }
    /// One actual, retained, proof-bound packet for the separate Lean-only
    /// checker. This is data, never generated Lean source or executable input.
    #[test]
    fn exact_original_u8_shift_packet_data_for_lean_no_launch() {
        let p = proof(
            "#[verified] #[total] fn main()->u8 ensures{result==0}{let a:u8=128;let c:u64=1;return a<<c;}",
        );
        let (e, elf) = candidate(&p);
        let observed = validate_emission(&p, &elf, &e).unwrap();
        assert_eq!((observed.exit_arg, observed.exit), (0, 0));
        let plan = guard_witness(&p, &e).unwrap();
        let [region] = plan.guards.as_slice() else {
            panic!("expected exactly one original checked shift");
        };
        assert_eq!(
            region.kind,
            WidthGuardKind::Shift {
                bits: 8,
                left: true,
                signed: false,
            }
        );
        let [guard] = e.guards.as_slice() else {
            panic!("expected one emitted guard");
        };
        assert_eq!((guard.start, guard.end), (region.start, region.end));
        assert!(guard.machine_guard);
        assert_eq!(region.end - region.start, 36);
        let [f] = p.program().functions.as_slice() else {
            panic!("expected single original closed root");
        };
        let site = guard.site;
        let b = &f.blocks[site.block];
        assert!(matches!(
            &b.statements[site.statement],
            Statement::Check { id, kind: CheckKind::Shift, .. } if *id == site.id
        ));
        assert!(p.check_proved(&f.name, site.id));
        let value = match b.statements.get(site.statement + 1) {
            Some(Statement::Assign { value, .. }) => value,
            None => match &b.terminator {
                Terminator::Return(value) => value,
                _ => panic!("original checked source return absent"),
            },
            _ => panic!("original checked shift has no adjacent source expression"),
        };
        let ExprKind::Binary(BinOp::Shl, lhs, rhs) = &value.kind else {
            panic!("original source shift differs");
        };
        assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&Ty::U8, &Ty::U8, &Ty::U64));
        let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
            panic!("first packet only binds two original local operands");
        };
        assert_eq!(f.locals[*lhs].ty, Ty::U8);
        assert_eq!(f.locals[*rhs].ty, Ty::U64);
        assert_ne!(lhs, rhs);

        // A top-level binary expression uses scratch zero. Its offset is
        // derived from the exact original dense-local count, not the
        // displacement encoded in the guard or its action metadata.
        let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
        let scratch = disp(f.locals.len());
        let op = |opcode: u8, slot: i32| {
            let mut bytes = vec![0x48, opcode, 0x85];
            bytes.extend_from_slice(&slot.to_le_bytes());
            bytes
        };
        let at = TEXT + region.start;
        let mut prep = op(0x8b, disp(*lhs));
        prep.extend(op(0x89, scratch));
        prep.extend(op(0x8b, disp(*rhs)));
        assert_eq!(
            &elf[at - prep.len()..at],
            prep.as_slice(),
            "actual adjacent local read, scratch write, count read differ"
        );
        let raw = &elf[at..TEXT + region.end];
        let trap = TEXT + plan.trap_offset.expect("checked failure target");
        assert_eq!(&elf[trap..trap + 2], &[0x0f, 0x0b]);
        // The envelope was independently validated above; the virtual PC
        // uses its original fixed ELF load base. The Lean checker receives
        // the retained raw bytes, not a reconstruction from the expected
        // assembler packet. Source identities are diagnostic metadata.
        let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
        println!(
            "\nOWN_O0_SHIFT_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {}",
            0x400000 + at,
            0x400000 + trap,
            plan.frame_bytes,
            f.locals.len(),
            lhs,
            rhs,
            site.block,
            site.statement,
            site.id,
            bytes,
        );
        assert_eq!(elf[TEXT..], e.bytes);
    }

    /// Three other unsigned widths, preserving the existing u8 gate.
    /// Each row carries the original proof-bound shape and retained bytes.
    #[test]
    fn exact_original_wide_shift_packets_data_for_lean_no_launch() {
        for (name, ty, bits, initial, packet_len) in [
            ("u16", Ty::U16, 16, 32768u64, 36),
            ("u32", Ty::U32, 32, 2147483648u64, 34),
            ("u64", Ty::U64, 64, 9223372036854775808u64, 32),
        ] {
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result==0}}{{let a:{name}={initial};let c:u64=1;return a<<c;}}"
            );
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!((observed.exit_arg, observed.exit), (0, 0));
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked shift");
            };
            assert_eq!(
                region.kind,
                WidthGuardKind::Shift {
                    bits,
                    left: true,
                    signed: false,
                }
            );
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted guard");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(guard.machine_guard);
            assert_eq!(region.end - region.start, packet_len);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Shift, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked shift has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Shl, lhs, rhs) = &value.kind else {
                panic!("original source shift differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &Ty::U64));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, Ty::U64);
            assert_ne!(lhs, rhs);

            // A top-level binary expression uses scratch zero. Its offset is
            // derived from the exact original dense-local count, not the
            // displacement encoded in the guard or its action metadata.
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(
                &elf[at - prep.len()..at],
                prep.as_slice(),
                "actual adjacent local read, scratch write, count read differ"
            );
            let raw = &elf[at..TEXT + region.end];
            let trap = TEXT + plan.trap_offset.expect("checked failure target");
            assert_eq!(&elf[trap..trap + 2], &[0x0f, 0x0b]);
            // The envelope was independently validated above; the virtual PC
            // uses its original fixed ELF load base. The Lean checker receives
            // the retained raw bytes, not a reconstruction from the expected
            // assembler packet. Source identities are diagnostic metadata.
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_WIDE_SHIFT_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                0x400000 + at,
                0x400000 + trap,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    /// Signed arithmetic right shifts, preserving both unsigned gates.
    /// Each row carries the original proof-bound shape and retained bytes.
    #[test]
    fn exact_original_signed_shr_packets_data_for_lean_no_launch() {
        for (name, ty, bits, initial) in [
            ("i8", Ty::I8, 8, i64::from(i8::MIN)),
            ("i16", Ty::I16, 16, i64::from(i16::MIN)),
            ("i32", Ty::I32, 32, i64::from(i32::MIN)),
            ("i64", Ty::I64, 64, i64::MIN),
        ] {
            let count = u64::from(bits - 1);
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result==-1}}{{let a:{name}={initial};let c:u64={count};return a>>c;}}"
            );
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!((observed.exit_arg, observed.exit), (u64::MAX, 255));
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked shift");
            };
            assert_eq!(
                region.kind,
                WidthGuardKind::Shift {
                    bits,
                    left: false,
                    signed: true,
                }
            );
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted guard");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(guard.machine_guard);
            assert_eq!(region.end - region.start, 32);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Shift, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked shift has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Shr, lhs, rhs) = &value.kind else {
                panic!("original source shift differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &Ty::U64));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, Ty::U64);
            assert_ne!(lhs, rhs);

            // A top-level binary expression uses scratch zero. Its offset is
            // derived from the exact original dense-local count, not the
            // displacement encoded in the guard or its action metadata.
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(
                &elf[at - prep.len()..at],
                prep.as_slice(),
                "actual adjacent local read, scratch write, count read differ"
            );
            // SAR already produces the canonical sign-extended word.
            // Check the actual initialization before the adjacent staging:
            // the signed minimum must be its original full u64 two's
            // complement word, not a narrow or zero-extended substitute.
            let init = |word: u64, slot: i32| {
                let mut bytes = vec![0x48, 0xb8];
                bytes.extend_from_slice(&word.to_le_bytes());
                bytes.extend(op(0x89, slot));
                bytes
            };
            let mut initial_bytes = init(initial as u64, disp(*lhs));
            initial_bytes.extend(init(count, disp(*rhs)));
            assert_eq!(
                &elf[TEXT + plan.block_offsets[site.block]..at - prep.len()],
                initial_bytes.as_slice(),
                "actual source-bound canonical signed/count initialization differs"
            );
            let raw = &elf[at..TEXT + region.end];
            let trap = TEXT + plan.trap_offset.expect("checked failure target");
            assert_eq!(&elf[trap..trap + 2], &[0x0f, 0x0b]);
            // The envelope was independently validated above; the virtual PC
            // uses its original fixed ELF load base. The Lean checker receives
            // the retained raw bytes, not a reconstruction from the expected
            // assembler packet. Source identities are diagnostic metadata.
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_SIGNED_SHR_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                0x400000 + at,
                0x400000 + trap,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    /// Signed finite-width left shifts, preserving all prior gates.
    /// Each row carries the original proof-bound shape and retained bytes.
    #[test]
    fn exact_original_signed_shl_packets_data_for_lean_no_launch() {
        for (name, ty, bits, expected, packet_len) in [
            ("i8", Ty::I8, 8, i64::from(i8::MIN), 36),
            ("i16", Ty::I16, 16, i64::from(i16::MIN), 36),
            ("i32", Ty::I32, 32, i64::from(i32::MIN), 35),
            ("i64", Ty::I64, 64, i64::MIN, 32),
        ] {
            let initial = -1i64;
            let count = u64::from(bits - 1);
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result=={expected}}}{{let a:{name}={initial};let c:u64={count};return a<<c;}}"
            );
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!(
                (observed.exit_arg, observed.exit),
                (expected as u64, expected as u8)
            );
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked shift");
            };
            assert_eq!(
                region.kind,
                WidthGuardKind::Shift {
                    bits,
                    left: true,
                    signed: true,
                }
            );
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted guard");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(guard.machine_guard);
            assert_eq!(region.end - region.start, packet_len);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Shift, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked shift has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Shl, lhs, rhs) = &value.kind else {
                panic!("original source shift differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &Ty::U64));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, Ty::U64);
            assert_ne!(lhs, rhs);

            // A top-level binary expression uses scratch zero. Its offset is
            // derived from the exact original dense-local count, not the
            // displacement encoded in the guard or its action metadata.
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(
                &elf[at - prep.len()..at],
                prep.as_slice(),
                "actual adjacent local read, scratch write, count read differ"
            );
            // The SHL suffix restores canonical signed width (except i64).
            // Check the actual initialization before the adjacent staging:
            // the signed -1 must be its original full u64 two's
            // complement word, not a narrow or zero-extended substitute.
            let init = |word: u64, slot: i32| {
                let mut bytes = vec![0x48, 0xb8];
                bytes.extend_from_slice(&word.to_le_bytes());
                bytes.extend(op(0x89, slot));
                bytes
            };
            let mut initial_bytes = init(initial as u64, disp(*lhs));
            initial_bytes.extend(init(count, disp(*rhs)));
            assert_eq!(
                &elf[TEXT + plan.block_offsets[site.block]..at - prep.len()],
                initial_bytes.as_slice(),
                "actual source-bound canonical signed/count initialization differs"
            );
            let raw = &elf[at..TEXT + region.end];
            let trap = TEXT + plan.trap_offset.expect("checked failure target");
            assert_eq!(&elf[trap..trap + 2], &[0x0f, 0x0b]);
            // The envelope was independently validated above; the virtual PC
            // uses its original fixed ELF load base. The Lean checker receives
            // the retained raw bytes, not a reconstruction from the expected
            // assembler packet. Source identities are diagnostic metadata.
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_SIGNED_SHL_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                0x400000 + at,
                0x400000 + trap,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    /// Unsigned logical right shifts, preserving both unsigned gates.
    /// Each row carries the original proof-bound shape and retained bytes.
    #[test]
    fn exact_original_unsigned_shr_packets_data_for_lean_no_launch() {
        for (name, ty, bits, initial) in [
            ("u8", Ty::U8, 8, u64::from(u8::MAX)),
            ("u16", Ty::U16, 16, u64::from(u16::MAX)),
            ("u32", Ty::U32, 32, u64::from(u32::MAX)),
            ("u64", Ty::U64, 64, u64::MAX),
        ] {
            let count = u64::from(bits - 1);
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result==1}}{{let a:{name}={initial};let c:u64={count};return a>>c;}}"
            );
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!((observed.exit_arg, observed.exit), (1, 1));
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked shift");
            };
            assert_eq!(
                region.kind,
                WidthGuardKind::Shift {
                    bits,
                    left: false,
                    signed: false,
                }
            );
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted guard");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(guard.machine_guard);
            assert_eq!(region.end - region.start, 32);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Shift, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked shift has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Shr, lhs, rhs) = &value.kind else {
                panic!("original source shift differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &Ty::U64));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, Ty::U64);
            assert_ne!(lhs, rhs);

            // A top-level binary expression uses scratch zero. Its offset is
            // derived from the exact original dense-local count, not the
            // displacement encoded in the guard or its action metadata.
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(
                &elf[at - prep.len()..at],
                prep.as_slice(),
                "actual adjacent local read, scratch write, count read differ"
            );
            // SHR already produces the canonical zero-extended word.
            // Check the actual initialization before the adjacent staging:
            // the unsigned maximum must be its original full u64
            // word, not a narrow or sign-extended substitute.
            let init = |word: u64, slot: i32| {
                let mut bytes = vec![0x48, 0xb8];
                bytes.extend_from_slice(&word.to_le_bytes());
                bytes.extend(op(0x89, slot));
                bytes
            };
            let mut initial_bytes = init(initial, disp(*lhs));
            initial_bytes.extend(init(count, disp(*rhs)));
            assert_eq!(
                &elf[TEXT + plan.block_offsets[site.block]..at - prep.len()],
                initial_bytes.as_slice(),
                "actual source-bound canonical unsigned/count initialization differs"
            );
            let raw = &elf[at..TEXT + region.end];
            let trap = TEXT + plan.trap_offset.expect("checked failure target");
            assert_eq!(&elf[trap..trap + 2], &[0x0f, 0x0b]);
            // The envelope was independently validated above; the virtual PC
            // uses its original fixed ELF load base. The Lean checker receives
            // the retained raw bytes, not a reconstruction from the expected
            // assembler packet. Source identities are diagnostic metadata.
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_UNSIGNED_SHR_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                0x400000 + at,
                0x400000 + trap,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    /// Actual full-word ADD packet, authorized by the original exact source
    /// overflow proof (no dynamic guard, no truncation). Bind the typed
    /// source constants and metadata independently before exporting data.
    #[test]
    fn exact_original_unsigned_add_packets_data_for_lean_no_launch() {
        for (name, ty, bits, max) in [
            ("u8", Ty::U8, 8, u64::from(u8::MAX)),
            ("u16", Ty::U16, 16, u64::from(u16::MAX)),
            ("u32", Ty::U32, 32, u64::from(u32::MAX)),
            ("u64", Ty::U64, 64, u64::MAX),
        ] {
            let initial = max - 1;
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result=={max}}}{{let a:{name}={initial};let b:{name}=1;return a+b;}}"
            );
            let overflowing = format!(
                "#[verified] #[total] fn main()->{name} ensures{{true}}{{let a:{name}={max};let b:{name}=1;return a+b;}}"
            );
            let overflow_ast = rable_syntax::parse(&overflowing).unwrap();
            let overflow_mir = rable_mir::lower(&overflow_ast).unwrap();
            assert!(
                rable_logic::verify(&overflow_mir).verified.is_none(),
                "overflow accepted as verified"
            );
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!((observed.exit_arg, observed.exit), (max, 255));
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked add");
            };
            assert_eq!(region.kind, WidthGuardKind::Add);
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted arithmetic region");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(!guard.machine_guard);
            assert!(plan.trap_offset.is_none());
            assert_eq!(region.end - region.start, 13);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Overflow, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked add has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Add, lhs, rhs) = &value.kind else {
                panic!("original source add differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &ty));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, ty);
            assert_ne!(lhs, rhs);
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(&elf[at - prep.len()..at], prep.as_slice());
            let init = |word: u64, slot: i32| {
                let mut bytes = vec![0x48, 0xb8];
                bytes.extend_from_slice(&word.to_le_bytes());
                bytes.extend(op(0x89, slot));
                bytes
            };
            let mut initial_bytes = init(initial, disp(*lhs));
            initial_bytes.extend(init(1, disp(*rhs)));
            assert_eq!(
                &elf[TEXT + plan.block_offsets[site.block]..at - prep.len()],
                initial_bytes.as_slice(),
                "actual source-bound unsigned initialization differs"
            );
            let finish = TEXT + region.end;
            let raw = &elf[at..finish];
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_UNSIGNED_ADD_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                0x400000 + at,
                0x400000 + finish,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                initial,
                1,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    /// Actual full-word IMUL packet, authorized by the original exact source
    /// overflow proof (no dynamic guard, no truncation). Bind the typed
    /// source constants and metadata independently before exporting data.
    #[test]
    fn exact_original_checked_mul_packets_data_for_lean_no_launch() {
        for (name, ty, bits, signed, min, max) in [
            ("u8", Ty::U8, 8, false, 0, u64::from(u8::MAX)),
            ("u16", Ty::U16, 16, false, 0, u64::from(u16::MAX)),
            ("u32", Ty::U32, 32, false, 0, u64::from(u32::MAX)),
            ("u64", Ty::U64, 64, false, 0, u64::MAX),
            ("i8", Ty::I8, 8, true, i64::from(i8::MIN), i8::MAX as u64),
            (
                "i16",
                Ty::I16,
                16,
                true,
                i64::from(i16::MIN),
                i16::MAX as u64,
            ),
            (
                "i32",
                Ty::I32,
                32,
                true,
                i64::from(i32::MIN),
                i32::MAX as u64,
            ),
            ("i64", Ty::I64, 64, true, i64::MIN, i64::MAX as u64),
        ] {
            let (left_text, initial, result_text, expected) = if signed {
                (
                    (min / 2).to_string(),
                    (min / 2) as u64,
                    min.to_string(),
                    min as u64,
                )
            } else {
                (
                    (max / 2).to_string(),
                    max / 2,
                    (max - 1).to_string(),
                    max - 1,
                )
            };
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result=={result_text}}}{{let a:{name}={left_text};let b:{name}=2;return a*b;}}"
            );
            let mut bounds = vec![max.to_string()];
            if signed {
                bounds.push(min.to_string());
            }
            for bound in bounds {
                let overflowing = format!(
                    "#[verified] #[total] fn main()->{name} ensures{{true}}{{let a:{name}={bound};let b:{name}=2;return a*b;}}"
                );
                let overflow_ast = rable_syntax::parse(&overflowing).unwrap();
                let overflow_mir = rable_mir::lower(&overflow_ast).unwrap();
                assert!(
                    rable_logic::verify(&overflow_mir).verified.is_none(),
                    "multiplication overflow accepted as verified"
                );
            }
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!(
                (observed.exit_arg, observed.exit),
                (expected, expected as u8)
            );
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked mul");
            };
            assert_eq!(region.kind, WidthGuardKind::Mul);
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted arithmetic region");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(!guard.machine_guard);
            assert!(plan.trap_offset.is_none());
            assert_eq!(region.end - region.start, 14);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Overflow, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked mul has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Mul, lhs, rhs) = &value.kind else {
                panic!("original source mul differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &ty));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, ty);
            assert_ne!(lhs, rhs);
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(&elf[at - prep.len()..at], prep.as_slice());
            let init = |word: u64, slot: i32| {
                let mut bytes = vec![0x48, 0xb8];
                bytes.extend_from_slice(&word.to_le_bytes());
                bytes.extend(op(0x89, slot));
                bytes
            };
            let mut initial_bytes = init(initial, disp(*lhs));
            initial_bytes.extend(init(2, disp(*rhs)));
            assert_eq!(
                &elf[TEXT + plan.block_offsets[site.block]..at - prep.len()],
                initial_bytes.as_slice(),
                "actual source-bound canonical initialization differs"
            );
            let finish = TEXT + region.end;
            let raw = &elf[at..finish];
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_CHECKED_MUL_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                usize::from(signed),
                0x400000 + at,
                0x400000 + finish,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                initial,
                2,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    /// Actual signed full-word ADD packet, authorized by the original exact source
    /// overflow proof (no dynamic guard, no truncation). Bind the typed
    /// source constants and metadata independently before exporting data.
    #[test]
    fn exact_original_signed_add_packets_data_for_lean_no_launch() {
        for (name, ty, bits, min, max) in [
            ("i8", Ty::I8, 8, i64::from(i8::MIN), i64::from(i8::MAX)),
            ("i16", Ty::I16, 16, i64::from(i16::MIN), i64::from(i16::MAX)),
            ("i32", Ty::I32, 32, i64::from(i32::MIN), i64::from(i32::MAX)),
            ("i64", Ty::I64, 64, i64::MIN, i64::MAX),
        ] {
            let initial = min as u64;
            let right = max as u64;
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result==-1}}{{let a:{name}={min};let b:{name}={max};return a+b;}}"
            );
            for (bound, delta) in [(max, 1), (min, -1)] {
                let overflowing = format!(
                    "#[verified] #[total] fn main()->{name} ensures{{true}}{{let a:{name}={bound};let b:{name}={delta};return a+b;}}"
                );
                let overflow_ast = rable_syntax::parse(&overflowing).unwrap();
                let overflow_mir = rable_mir::lower(&overflow_ast).unwrap();
                assert!(
                    rable_logic::verify(&overflow_mir).verified.is_none(),
                    "signed overflow accepted as verified"
                );
            }
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!((observed.exit_arg, observed.exit), (u64::MAX, 255));
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked add");
            };
            assert_eq!(region.kind, WidthGuardKind::Add);
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted arithmetic region");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(!guard.machine_guard);
            assert!(plan.trap_offset.is_none());
            assert_eq!(region.end - region.start, 13);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Overflow, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked add has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Add, lhs, rhs) = &value.kind else {
                panic!("original source add differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &ty));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, ty);
            assert_ne!(lhs, rhs);
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(&elf[at - prep.len()..at], prep.as_slice());
            let init = |word: u64, slot: i32| {
                let mut bytes = vec![0x48, 0xb8];
                bytes.extend_from_slice(&word.to_le_bytes());
                bytes.extend(op(0x89, slot));
                bytes
            };
            let mut initial_bytes = init(initial, disp(*lhs));
            initial_bytes.extend(init(right, disp(*rhs)));
            assert_eq!(
                &elf[TEXT + plan.block_offsets[site.block]..at - prep.len()],
                initial_bytes.as_slice(),
                "actual source-bound signed initialization differs"
            );
            let finish = TEXT + region.end;
            let raw = &elf[at..finish];
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_SIGNED_ADD_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                0x400000 + at,
                0x400000 + finish,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                initial,
                right,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    /// Actual signed full-word SUB packet, authorized by the original exact source
    /// overflow proof (no dynamic guard, no truncation). Bind the typed
    /// source constants and metadata independently before exporting data.
    #[test]
    fn exact_original_signed_sub_packets_data_for_lean_no_launch() {
        for (name, ty, bits, min, max) in [
            ("i8", Ty::I8, 8, i64::from(i8::MIN), i64::from(i8::MAX)),
            ("i16", Ty::I16, 16, i64::from(i16::MIN), i64::from(i16::MAX)),
            ("i32", Ty::I32, 32, i64::from(i32::MIN), i64::from(i32::MAX)),
            ("i64", Ty::I64, 64, i64::MIN, i64::MAX),
        ] {
            let initial = min as u64;
            let right_value = min + 1;
            let right = right_value as u64;
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result==-1}}{{let a:{name}={min};let b:{name}={right_value};return a-b;}}"
            );
            for (bound, delta) in [(max, -1), (min, 1)] {
                let overflowing = format!(
                    "#[verified] #[total] fn main()->{name} ensures{{true}}{{let a:{name}={bound};let b:{name}={delta};return a-b;}}"
                );
                let overflow_ast = rable_syntax::parse(&overflowing).unwrap();
                let overflow_mir = rable_mir::lower(&overflow_ast).unwrap();
                assert!(
                    rable_logic::verify(&overflow_mir).verified.is_none(),
                    "signed overflow accepted as verified"
                );
            }
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!((observed.exit_arg, observed.exit), (u64::MAX, 255));
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked sub");
            };
            assert_eq!(region.kind, WidthGuardKind::Sub);
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted arithmetic region");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(!guard.machine_guard);
            assert!(plan.trap_offset.is_none());
            assert_eq!(region.end - region.start, 13);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Overflow, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked sub has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Sub, lhs, rhs) = &value.kind else {
                panic!("original source sub differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &ty));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, ty);
            assert_ne!(lhs, rhs);
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(&elf[at - prep.len()..at], prep.as_slice());
            let init = |word: u64, slot: i32| {
                let mut bytes = vec![0x48, 0xb8];
                bytes.extend_from_slice(&word.to_le_bytes());
                bytes.extend(op(0x89, slot));
                bytes
            };
            let mut initial_bytes = init(initial, disp(*lhs));
            initial_bytes.extend(init(right, disp(*rhs)));
            assert_eq!(
                &elf[TEXT + plan.block_offsets[site.block]..at - prep.len()],
                initial_bytes.as_slice(),
                "actual source-bound signed initialization differs"
            );
            let finish = TEXT + region.end;
            let raw = &elf[at..finish];
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_SIGNED_SUB_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                0x400000 + at,
                0x400000 + finish,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                initial,
                right,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    /// Actual full-word SUB packet, authorized by the original exact source
    /// overflow proof (no dynamic guard, no truncation). Bind the typed
    /// source constants and metadata independently before exporting data.
    #[test]
    fn exact_original_unsigned_sub_packets_data_for_lean_no_launch() {
        for (name, ty, bits, max) in [
            ("u8", Ty::U8, 8, u64::from(u8::MAX)),
            ("u16", Ty::U16, 16, u64::from(u16::MAX)),
            ("u32", Ty::U32, 32, u64::from(u32::MAX)),
            ("u64", Ty::U64, 64, u64::MAX),
        ] {
            let initial = max;
            let right = max - 1;
            let source = format!(
                "#[verified] #[total] fn main()->{name} ensures{{result==1}}{{let a:{name}={initial};let b:{name}={right};return a-b;}}"
            );
            let underflowing = format!(
                "#[verified] #[total] fn main()->{name} ensures{{true}}{{let a:{name}=0;let b:{name}=1;return a-b;}}"
            );
            let underflow_ast = rable_syntax::parse(&underflowing).unwrap();
            let underflow_mir = rable_mir::lower(&underflow_ast).unwrap();
            assert!(
                rable_logic::verify(&underflow_mir).verified.is_none(),
                "underflow accepted as verified"
            );
            let p = proof(&source);
            let (e, elf) = candidate(&p);
            let observed = validate_emission(&p, &elf, &e).unwrap();
            assert_eq!((observed.exit_arg, observed.exit), (1, 1));
            let plan = guard_witness(&p, &e).unwrap();
            let [region] = plan.guards.as_slice() else {
                panic!("expected exactly one original checked sub");
            };
            assert_eq!(region.kind, WidthGuardKind::Sub);
            let [guard] = e.guards.as_slice() else {
                panic!("expected one emitted arithmetic region");
            };
            assert_eq!((guard.start, guard.end), (region.start, region.end));
            assert!(!guard.machine_guard);
            assert!(plan.trap_offset.is_none());
            assert_eq!(region.end - region.start, 13);
            let [f] = p.program().functions.as_slice() else {
                panic!("expected single original closed root");
            };
            let site = guard.site;
            let b = &f.blocks[site.block];
            assert!(matches!(
                &b.statements[site.statement],
                Statement::Check { id, kind: CheckKind::Overflow, .. } if *id == site.id
            ));
            assert!(p.check_proved(&f.name, site.id));
            let value = match b.statements.get(site.statement + 1) {
                Some(Statement::Assign { value, .. }) => value,
                None => match &b.terminator {
                    Terminator::Return(value) => value,
                    _ => panic!("original checked source return absent"),
                },
                _ => panic!("original checked sub has no adjacent source expression"),
            };
            let ExprKind::Binary(BinOp::Sub, lhs, rhs) = &value.kind else {
                panic!("original source sub differs");
            };
            assert_eq!((&value.ty, &lhs.ty, &rhs.ty), (&ty, &ty, &ty));
            let (ExprKind::Local(lhs), ExprKind::Local(rhs)) = (&lhs.kind, &rhs.kind) else {
                panic!("first packet only binds two original local operands");
            };
            assert_eq!(f.locals[*lhs].ty, ty);
            assert_eq!(f.locals[*rhs].ty, ty);
            assert_ne!(lhs, rhs);
            let disp = |index: usize| -i32::try_from((index + 1) * 8).unwrap();
            let scratch = disp(f.locals.len());
            let op = |opcode: u8, slot: i32| {
                let mut bytes = vec![0x48, opcode, 0x85];
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes
            };
            let at = TEXT + region.start;
            let mut prep = op(0x8b, disp(*lhs));
            prep.extend(op(0x89, scratch));
            prep.extend(op(0x8b, disp(*rhs)));
            assert_eq!(&elf[at - prep.len()..at], prep.as_slice());
            let init = |word: u64, slot: i32| {
                let mut bytes = vec![0x48, 0xb8];
                bytes.extend_from_slice(&word.to_le_bytes());
                bytes.extend(op(0x89, slot));
                bytes
            };
            let mut initial_bytes = init(initial, disp(*lhs));
            initial_bytes.extend(init(right, disp(*rhs)));
            assert_eq!(
                &elf[TEXT + plan.block_offsets[site.block]..at - prep.len()],
                initial_bytes.as_slice(),
                "actual source-bound unsigned initialization differs"
            );
            let finish = TEXT + region.end;
            let raw = &elf[at..finish];
            let bytes = raw.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
            println!(
                "\nOWN_O0_UNSIGNED_SUB_BRIDGE_V1 {} {} {} {} {} {} {} {} {} {} {} {} {}",
                bits,
                0x400000 + at,
                0x400000 + finish,
                plan.frame_bytes,
                f.locals.len(),
                lhs,
                rhs,
                site.block,
                site.statement,
                site.id,
                initial,
                right,
                bytes,
            );
            assert_eq!(elf[TEXT..], e.bytes);
        }
    }

    const SHR: &str = "#[verified] #[total] fn main()->i8 ensures{result==-4}{let a:i8=-8;let c:u64=1;return a>>c;}";
    #[test]
    fn signed_and_unsigned_guarded_operations_match_full_source_word() {
        for (src, want) in [
            (SHR, (-4i64) as u64),
            (
                "#[verified] #[total] fn main()->u8 ensures{result==0}{let a:u8=128;let c:u64=1;return a<<c;}",
                0,
            ),
            (
                "#[verified] #[total] fn main()->i64 ensures{result==-1}{let a:i64=-9223372036854775808;let c:u64=63;return a>>c;}",
                u64::MAX,
            ),
            (
                "#[verified] #[total] fn main()->u16 ensures{result==1}{let a:u16=65535;let c:u64=15;return a>>c;}",
                1,
            ),
            (
                "#[verified] #[total] fn main()->i16 ensures{result==-2}{let a:i16=-7;let b:i16=3;return a/b;}",
                (-2i64) as u64,
            ),
            (
                "#[verified] #[total] fn main()->i32 ensures{result==-1}{let a:i32=-7;let b:i32=3;return a%b;}",
                u64::MAX,
            ),
            (
                "#[verified] #[total] fn main()->u64 ensures{result==6148914691236517205}{let a:u64=18446744073709551615;let b:u64=3;return a/b;}",
                6148914691236517205,
            ),
            (
                "#[verified] #[total] fn main()->u8 ensures{result==255}{let a:i16=255;return cast::<u8>(a);}",
                255,
            ),
            (
                "#[verified] #[total] fn main()->i8 ensures{result==-128}{let a:i16=-128;return cast::<i8>(a);}",
                (-128i64) as u64,
            ),
            (
                "#[verified] #[total] fn main()->i8 ensures{result==127}{let a:u16=127;return cast::<i8>(a);}",
                127,
            ),
            (
                "#[verified] #[total] fn main()->i16 ensures{result==-1}{let a:i8=0;let b:i8=~a;return cast::<i16>(b);}",
                u64::MAX,
            ),
            (
                "#[verified] #[total] fn main()->i8 ensures{result==127}{let a:i8=-127;return -a;}",
                127,
            ),
            (
                "#[verified] #[total] fn main()->u16 ensures{result==65535}{let a:u16=65534;return a+1;}",
                65535,
            ),
            (
                "#[verified] #[total] fn main()->i16 ensures{result==-32768}{let a:i16=-16384;return a*2;}",
                (-32768i64) as u64,
            ),
            (
                "#[verified] #[total] fn main()->bool ensures{result==true}{let a:i8=-1;let b:i8=0;return a<b;}",
                1,
            ),
            (
                "#[verified] #[total] fn main()->bool ensures{result==true}{let a:u64=18446744073709551615;let b:u64=1;return a>b;}",
                1,
            ),
        ] {
            accepted(src, want);
        }
    }
    #[test]
    fn wrong_sign_same_low_byte_and_bypassed_guards_are_rejected() {
        let p = proof(SHR);
        let (e, elf) = candidate(&p);
        let plan = guard_witness(&p, &e).unwrap();
        let expected = validate_emission(&p, &elf, &e).unwrap();
        // Logical and arithmetic shifts of this sign-extended word leave
        // the SAME observable low byte while the full sign differs.
        let mut wrong_sign = elf.clone();
        let pos = wrong_sign[TEXT..]
            .windows(3)
            .position(|w| w == [0x48, 0xd3, 0xf8])
            .unwrap()
            + TEXT;
        wrong_sign[pos + 2] = 0xe8;
        let wrong_model = model_linux_elf(&wrong_sign, FUEL).unwrap();
        assert_eq!(wrong_model.exit, expected.exit);
        assert_ne!(wrong_model.exit_arg, expected.exit_arg);
        assert!(compare_image(&p, &wrong_sign, &plan).is_err());
        // Bypass a live full-width count check by modifying its destination.
        // A valid source count still yields the same answer, but the branch
        // no longer leads to the exact independently required guard trap.
        let mut wrong_guard = elf.clone();
        let pos = wrong_guard[TEXT..]
            .windows(2)
            .position(|w| w == [0x0f, 0x83])
            .unwrap()
            + TEXT;
        wrong_guard[pos + 2..pos + 6].fill(0);
        assert_eq!(
            model_linux_elf(&wrong_guard, FUEL).unwrap().exit_arg,
            expected.exit_arg
        );
        assert!(compare_image(&p, &wrong_guard, &plan).is_err());
        let p2 = proof("#[verified] #[total] fn main()->i8 ensures{result==-1}{return -1;}");
        let (e2, elf2) = candidate(&p2);
        let plan2 = guard_witness(&p2, &e2).unwrap();
        let mut noncanonical = elf2.clone();
        let pos = noncanonical[TEXT..]
            .windows(10)
            .position(|w| {
                w[0] == 0x48 && (0xb8..=0xb9).contains(&w[1]) && w[2..] == u64::MAX.to_le_bytes()
            })
            .unwrap()
            + TEXT;
        noncanonical[pos + 9] = 0;
        let mutated = model_linux_elf(&noncanonical, FUEL).unwrap();
        assert_eq!(mutated.exit, 255);
        assert_ne!(mutated.exit_arg, u64::MAX);
        assert!(compare_image(&p2, &noncanonical, &plan2).is_err());
        validate_emission(&p, &elf, &e).unwrap();
        validate_emission(&p2, &elf2, &e2).unwrap();
        // Loosening a checked narrowing cast's source bound changes no
        // value in this valid case. Exact source-derived guard still rejects.
        let cast = proof(
            "#[verified] #[total] fn main()->i8 ensures{result==-128}{let a:i16=-128;return cast::<i8>(a);}",
        );
        let (ce, ci) = candidate(&cast);
        let cp = guard_witness(&cast, &ce).unwrap();
        let mut bad = ci.clone();
        let at = bad[TEXT..]
            .windows(10)
            .position(|w| w[..2] == [0x48, 0xb9] && w[2..] == ((-128i64) as u64).to_le_bytes())
            .unwrap()
            + TEXT;
        bad[at + 2] = 0x7f;
        assert_eq!(
            model_linux_elf(&bad, FUEL).unwrap().exit_arg,
            (-128i64) as u64
        );
        assert!(compare_image(&cast, &bad, &cp).is_err());
        // The narrow signed MIN/-1 branch is NOT executed for divisor 3.
        // Its altered minimum must nevertheless fail independent decoding.
        let div = proof(
            "#[verified] #[total] fn main()->i16 ensures{result==-2}{let a:i16=-7;let b:i16=3;return a/b;}",
        );
        let (de, di) = candidate(&div);
        let dp = guard_witness(&div, &de).unwrap();
        let mut bad = di.clone();
        let at = bad[TEXT..]
            .windows(10)
            .position(|w| w[..2] == [0x48, 0xb9] && w[2..] == ((-32768i64) as u64).to_le_bytes())
            .unwrap()
            + TEXT;
        bad[at + 2] = 1;
        assert_eq!(
            model_linux_elf(&bad, FUEL).unwrap().exit_arg,
            (-2i64) as u64
        );
        assert!(compare_image(&div, &bad, &dp).is_err());
    }
    #[test]
    fn invalid_source_width_operations_never_acquire_emission() {
        for src in [
            "#[verified] #[total] fn main()->u8 {let a:u8=128;let c:u64=8;return a<<c;}",
            "#[verified] #[total] fn main()->i8 {let a:i8=-128;let b:i8=-1;return a/b;}",
            "#[verified] #[total] fn main()->u16 {let a:u16=10;let b:u16=0;return a/b;}",
            "#[verified] #[total] fn main()->u8 {let a:i16=-1;return cast::<u8>(a);}",
        ] {
            if let Some(p) = maybe_proof(src) {
                assert!(
                    emit_width(&p).is_err(),
                    "invalid original became width emission: {src}"
                );
            }
        }
    }
}
