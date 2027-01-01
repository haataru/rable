//! Independent source/model comparison for exact private direct-call O0.
//! No assembler helpers or lowering plans construct expected values.
use super::{
    wide_direct::{WideDirectEmission, WideFunction},
    width_abi::ScalarTransport,
    width_lower::GuardSite,
    width_validate::expected_guard,
};
use rable_logic::VerifiedProgram;
use rable_mir::{Expr, ExprKind, Function, Statement, Terminator, Ty};
use rable_semantics::{
    O0CallSiteId, O0MachineCall, O0MachineFunction, O0MachineObservation, O0MachinePlan,
    O0WordKind, Outcome, WideCallFunction, WideCallTail, WidthGuardKind, WidthGuardPlan,
    WidthGuardRegion, compare_model_return, execute, execute_closed_o0_stack32_calls,
    execute_closed_o0_wide_calls, model_closed_o0_stack32_calls_elf,
    model_closed_o0_wide_calls_elf,
};
#[cfg(any(test, feature = "own-o0-experimental"))]
use rable_semantics::{
    execute_selected_o0_stack8_calls, execute_selected_o0_stack32_calls,
    execute_selected_o0_wide_calls, model_selected_o0_stack8_calls_elf,
    model_selected_o0_stack32_calls_elf, model_selected_o0_wide_calls_elf,
};
use std::collections::{BTreeMap, BTreeSet};
const FUEL: u64 = 100_000;

fn kind(t: &Ty) -> Result<O0WordKind, String> {
    match t {
        Ty::U64 => Ok(O0WordKind::U64),
        Ty::Bool => Ok(O0WordKind::Bool),
        Ty::U8 => Ok(O0WordKind::U8),
        Ty::U16 => Ok(O0WordKind::U16),
        Ty::U32 => Ok(O0WordKind::U32),
        Ty::I8 => Ok(O0WordKind::I8),
        Ty::I16 => Ok(O0WordKind::I16),
        Ty::I32 => Ok(O0WordKind::I32),
        Ty::I64 => Ok(O0WordKind::I64),
        _ => Err("direct O0 non-scalar type in independent source witness".into()),
    }
}
fn witness(
    proof: &VerifiedProgram,
    candidate: &WideDirectEmission,
    selected: Option<&str>,
    transport: ScalarTransport,
) -> Result<(O0MachinePlan, Vec<WideCallFunction>), String> {
    let limit = transport.limit();
    let source = &proof.program().functions;
    if !(2..=16).contains(&source.len()) {
        return Err("direct O0 source count outside bound".into());
    }
    let mut names = BTreeMap::new();
    for (id, f) in source.iter().enumerate() {
        if names.insert(f.name.as_str(), id).is_some() {
            return Err("duplicate function name".into());
        }
    }
    let root = if let Some(entry) = selected {
        let f = rable_mir::freestanding_entry(proof.program(), entry)?;
        let id = *names.get(entry).ok_or("original selected source absent")?;
        if !std::ptr::eq(f, &source[id]) || f.name == "main" {
            return Err("selected original object source differs".into());
        }
        id
    } else {
        *names.get("main").ok_or("original main absent")?
    };
    if !source[root].params.is_empty() {
        return Err(if selected.is_none() {
            "main parameters absent from initial subset"
        } else {
            "selected parameters outside closed object subset"
        }
        .into());
    }
    // Derive the selected closure independently from the original stored
    // calls (including proof-dead source sites), not the emitter's catalog.
    // The ordinary route still requires the whole original function set.
    let active: BTreeSet<usize> = if selected.is_some() {
        let mut found = BTreeSet::new();
        let mut queue = vec![root];
        while let Some(id) = queue.pop() {
            if !found.insert(id) {
                continue;
            }
            if source[id].name == "main" || source[id].blocks.len() > super::MAX_BLOCKS {
                return Err("selected closure main or block extent differs".into());
            }
            source[id]
                .blocks
                .iter()
                .try_fold(0usize, |n, b| {
                    n.checked_add(b.statements.len())
                        .filter(|&n| n <= super::MAX_STATEMENTS)
                })
                .ok_or("selected source statement bound")?;
            for stmt in source[id].blocks.iter().flat_map(|b| &b.statements) {
                if let Statement::Call { function, .. } = stmt {
                    queue.push(
                        *names
                            .get(function.as_str())
                            .ok_or("selected original callee absent")?,
                    );
                }
            }
        }
        found
    } else {
        (0..source.len()).collect()
    };
    if !(2..=16).contains(&active.len())
        || !candidate
            .functions
            .iter()
            .map(|f| f.function)
            .eq(std::iter::once(root).chain(active.iter().copied().filter(|&id| id != root)))
    {
        return Err("exact original wide function order/closure differs".into());
    }
    let mut live = BTreeMap::new();
    let mut staging = vec![0; source.len()];
    let mut edges = vec![BTreeSet::new(); source.len()];
    let mut types = vec![None; source.len()];
    for (id, f) in source.iter().enumerate() {
        if !active.contains(&id) {
            continue;
        }
        if !f.verified
            || !f.total
            || f.params.len() > limit
            || f.requires
                .iter()
                .any(|e| e.ty != Ty::Bool || e.kind != rable_mir::ExprKind::Bool(true))
        {
            return Err("direct O0 original function precondition/profile differs".into());
        }
        let local_types = f
            .locals
            .iter()
            .map(|l| kind(&l.ty))
            .collect::<Result<Vec<_>, _>>()?;
        let result = kind(&f.ret)?;
        let mut ps = BTreeSet::new();
        if f.params
            .iter()
            .any(|&p| p >= local_types.len() || f.locals[p].mutable || !ps.insert(p))
        {
            return Err("direct O0 invalid original formal".into());
        }
        types[id] = Some((local_types, result));
        for (block, b) in f.blocks.iter().enumerate() {
            for (statement, s) in b.statements.iter().enumerate() {
                if let Statement::Call {
                    dest,
                    function,
                    args,
                } = s
                {
                    let callee = *names
                        .get(function.as_str())
                        .ok_or("direct O0 original callee absent")?;
                    let g = &source[callee];
                    if callee == root
                        || !active.contains(&callee)
                        || *dest >= f.locals.len()
                        || f.locals[*dest].ty != g.ret
                        || args.len() != g.params.len()
                        || args.len() > limit
                        || args
                            .iter()
                            .zip(&g.params)
                            .any(|(a, &p)| g.locals.get(p).is_none_or(|l| a.ty != l.ty))
                    {
                        return Err("direct O0 original typed call differs".into());
                    }
                    staging[id] = staging[id].max(args.len());
                    edges[id].insert(callee);
                    if !proof.block_unreachable(&f.name, block) {
                        let site = O0CallSiteId {
                            caller: id,
                            block,
                            statement,
                            callee,
                            destination: *dest,
                        };
                        if live.insert((id, block, statement), site).is_some() {
                            return Err("duplicate original site".into());
                        }
                    }
                }
            }
        }
    }
    fn closure(
        id: usize,
        edges: &[BTreeSet<usize>],
        active: &mut Vec<usize>,
        depth: &mut [usize],
    ) -> Result<usize, String> {
        if active.contains(&id) || active.len() >= 8 {
            return Err("recursive or excessive original direct O0 closure".into());
        }
        if depth[id] > 0 {
            return Ok(depth[id]);
        }
        active.push(id);
        let mut n = 1;
        for &g in &edges[id] {
            n = n.max(1 + closure(g, edges, active, depth)?);
        }
        active.pop();
        if n > 8 {
            return Err("direct O0 original depth exceeds bound".into());
        }
        depth[id] = n;
        Ok(n)
    }
    let mut depths = vec![0; source.len()];
    closure(root, &edges, &mut vec![], &mut depths)?;
    if active.iter().any(|&id| depths[id] == 0) {
        return Err("disconnected direct O0 source function".into());
    }
    let mut functions = Vec::new();
    let mut guards = vec![];
    let mut frames = vec![0; source.len()];
    for e in &candidate.functions {
        let f = source
            .get(e.function)
            .ok_or("direct O0 unknown function witness")?;
        let (locals, result) = types[e.function]
            .as_ref()
            .ok_or("unexpected emitted original source function")?;
        if e.staging_words != staging[e.function]
            || super::word_width::WordKind::from_ty(&f.ret).map_err(|why| format!("{why:?}"))?
                != e.result
        {
            return Err("wide call staging/result kind differs".into());
        }
        guards.push(guard_function(proof, f, e)?);
        frames[e.function] = e.frame_bytes as usize;
        functions.push(O0MachineFunction {
            function: e.function,
            start: e.start,
            end: e.end,
            frame_bytes: e.frame_bytes as usize,
            locals: locals.clone(),
            scratch_words: e.scratch_words,
            staging_words: staging[e.function],
            parameters: f.params.clone(),
            result: *result,
        });
    }
    let mut calls = Vec::new();
    for c in &candidate.calls {
        let site = live
            .remove(&(c.caller, c.block, c.statement))
            .ok_or("unbound emitted source call site")?;
        if c.callee != site.callee {
            return Err("emitted source call target differs".into());
        }
        calls.push(O0MachineCall {
            site,
            offset: c.offset,
        });
    }
    if !live.is_empty() || functions.len() != active.len() {
        return Err("direct O0 machine/source witness missing call or function".into());
    }
    fn stack(
        id: usize,
        edges: &[BTreeSet<usize>],
        frames: &[usize],
        memo: &mut [Option<usize>],
    ) -> usize {
        if let Some(n) = memo[id] {
            return n;
        }
        let n = frames[id]
            + 16
            + edges[id]
                .iter()
                .map(|&g| stack(g, edges, frames, memo))
                .max()
                .unwrap_or(0);
        memo[id] = Some(n);
        n
    }
    let chain = stack(root, &edges, &frames, &mut vec![None; frames.len()]);
    if candidate.entry != root
        || candidate.max_depth != depths[root]
        || candidate.max_chain_bytes != chain
        || chain > 32768
    {
        return Err("wide call original closure bounds differ".into());
    }
    Ok((
        O0MachinePlan {
            root,
            functions,
            calls,
        },
        guards,
    ))
}
pub(super) fn validate_emission(
    proof: &VerifiedProgram,
    bytes: &[u8],
    candidate: &WideDirectEmission,
) -> Result<O0MachineObservation, String> {
    validate_closed_transport(proof, bytes, candidate, ScalarTransport::Register6)
}

pub(super) fn validate_closed_stack32_emission(
    proof: &VerifiedProgram,
    bytes: &[u8],
    candidate: &WideDirectEmission,
) -> Result<O0MachineObservation, String> {
    validate_closed_transport(proof, bytes, candidate, ScalarTransport::Stack32)
}

fn validate_closed_transport(
    proof: &VerifiedProgram,
    bytes: &[u8],
    candidate: &WideDirectEmission,
    transport: ScalarTransport,
) -> Result<O0MachineObservation, String> {
    if bytes.get(193..) != Some(candidate.bytes.as_slice()) {
        return Err("wide call retained bytes differ".into());
    }
    // Closed mode witnesses every original function, not a selected closure.
    let (plan, guards) = witness(proof, candidate, None, transport)?;
    let (value, events) = match transport {
        ScalarTransport::Register6 => execute_closed_o0_wide_calls(proof.program(), FUEL)?,
        ScalarTransport::Stack32 => execute_closed_o0_stack32_calls(proof.program(), FUEL)?,
        ScalarTransport::Stack8 => {
            return Err("ordinary eight-word transport has no explicit route".into());
        }
    };
    let independent = execute(proof.program(), "main", &[], FUEL);
    if independent != Outcome::Returned(value) {
        return Err("wide source trace return differs".into());
    }
    let actual = match transport {
        ScalarTransport::Register6 => model_closed_o0_wide_calls_elf(bytes, FUEL, &plan, &guards)?,
        ScalarTransport::Stack32 => model_closed_o0_stack32_calls_elf(bytes, FUEL, &plan, &guards)?,
        ScalarTransport::Stack8 => {
            return Err("ordinary eight-word transport has no explicit route".into());
        }
    };
    compare_model_return(&independent, &actual.elf)?;
    if actual.elf.exit != actual.elf.exit_arg as u8
        || actual.events != events
        || actual.max_depth > candidate.max_depth
        || actual.max_stack_bytes > candidate.max_chain_bytes
    {
        return Err("wide call full original argument/return/store trace or stack differs".into());
    }
    Ok(actual)
}

/// Selected original parameterless freestanding object data model. The own
/// emitted object text has already been extracted and symbol-bound by the
/// object gate; compare all original call/argument/result/store chronology.
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) fn validate_selected_emission(
    proof: &VerifiedProgram,
    entry: &str,
    bytes: &[u8],
    candidate: &WideDirectEmission,
) -> Result<O0MachineObservation, String> {
    validate_selected_transport(proof, entry, bytes, candidate, ScalarTransport::Register6)
}
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) fn validate_selected_stack8_emission(
    proof: &VerifiedProgram,
    entry: &str,
    bytes: &[u8],
    candidate: &WideDirectEmission,
) -> Result<O0MachineObservation, String> {
    validate_selected_transport(proof, entry, bytes, candidate, ScalarTransport::Stack8)
}
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) fn validate_selected_stack32_emission(
    proof: &VerifiedProgram,
    entry: &str,
    bytes: &[u8],
    candidate: &WideDirectEmission,
) -> Result<O0MachineObservation, String> {
    validate_selected_transport(proof, entry, bytes, candidate, ScalarTransport::Stack32)
}
#[cfg(any(test, feature = "own-o0-experimental"))]
fn validate_selected_transport(
    proof: &VerifiedProgram,
    entry: &str,
    bytes: &[u8],
    candidate: &WideDirectEmission,
    transport: ScalarTransport,
) -> Result<O0MachineObservation, String> {
    if bytes.get(193..) != Some(candidate.bytes.as_slice()) {
        return Err("selected wide actual object bytes differ".into());
    }
    let (plan, guards) = witness(proof, candidate, Some(entry), transport)?;
    let mut ids = plan
        .functions
        .iter()
        .map(|f| f.function)
        .collect::<Vec<_>>();
    ids.sort_unstable();
    let (value, events) = match transport {
        ScalarTransport::Register6 => execute_selected_o0_wide_calls(proof.program(), entry, FUEL)?,
        ScalarTransport::Stack8 => execute_selected_o0_stack8_calls(proof.program(), entry, FUEL)?,
        ScalarTransport::Stack32 => {
            execute_selected_o0_stack32_calls(proof.program(), entry, FUEL)?
        }
    };
    let independent = execute(proof.program(), entry, &[], FUEL);
    if independent != Outcome::Returned(value) {
        return Err("selected wide source return differs".into());
    }
    let actual = match transport {
        ScalarTransport::Register6 => {
            model_selected_o0_wide_calls_elf(bytes, FUEL, &plan, &guards, &ids)?
        }
        ScalarTransport::Stack8 => {
            model_selected_o0_stack8_calls_elf(bytes, FUEL, &plan, &guards, &ids)?
        }
        ScalarTransport::Stack32 => {
            model_selected_o0_stack32_calls_elf(bytes, FUEL, &plan, &guards, &ids)?
        }
    };
    compare_model_return(&independent, &actual.elf)?;
    if actual.elf.exit != actual.elf.exit_arg as u8
        || actual.events != events
        || actual.max_depth > candidate.max_depth
        || actual.max_stack_bytes > candidate.max_chain_bytes
    {
        return Err(
            "selected wide original argument/return/store chronology or stack differs".into(),
        );
    }
    Ok(actual)
}
fn scratch_need(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Binary(_, a, b) => scratch_need(a).max(1 + scratch_need(b)),
        ExprKind::Unary(_, a) | ExprKind::Cast(a) => scratch_need(a),
        _ => 0,
    }
}
pub(super) fn guard_function(
    p: &VerifiedProgram,
    f: &Function,
    e: &WideFunction,
) -> Result<WideCallFunction, String> {
    if f.blocks.len() != e.block_offsets.len()
        || f.entry >= f.blocks.len()
        || e.block_offsets.is_empty()
        || e.block_offsets.windows(2).any(|p| p[0] >= p[1])
    {
        return Err("wide call original blocks differ".into());
    }
    let size = e.end.checked_sub(e.start).ok_or("wide function range")?;
    let limit = e.trap_offset.unwrap_or(size);
    if limit > size || e.block_offsets.last().is_none_or(|&b| b >= limit) {
        return Err("wide function extent".into());
    }
    let mut checks = BTreeMap::new();
    let mut guards = BTreeMap::new();
    let mut tails = vec![];
    let mut scratch = 0;
    for (block, b) in f.blocks.iter().enumerate() {
        let dead = p.block_unreachable(&f.name, block);
        let mut adj = None;
        let mut discover = |check: Option<GuardSite>, expr: &Expr| -> Result<(), String> {
            scratch = scratch.max(scratch_need(expr));
            if !dead && let Some((kind, g)) = expected_guard(expr)? {
                let s = check.ok_or("wide original guarded expression absent adjacent check")?;
                if s.kind != kind || guards.insert((s.block, s.statement), (s, g)).is_some() {
                    return Err("wide original guard identity differs".into());
                }
            }
            Ok(())
        };
        for (statement, s) in b.statements.iter().enumerate() {
            match s {
                Statement::Check { id, kind, .. } => {
                    let site = GuardSite {
                        block,
                        statement,
                        id: *id,
                        kind: *kind,
                    };
                    if !dead
                        && (!p.check_proved(&f.name, *id)
                            || checks.insert((block, statement), site).is_some())
                    {
                        return Err("wide original unproved/reused check".into());
                    }
                    adj = Some(site);
                }
                Statement::Assign { value, .. } => discover(adj.take(), value)?,
                Statement::Call { args, .. } => {
                    adj = None;
                    for arg in args {
                        discover(None, arg)?;
                    }
                }
            }
        }
        let tail = match &b.terminator {
            Terminator::Goto(to) => WideCallTail::Jump(*to),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } => {
                discover(adj.take(), condition)?;
                WideCallTail::Branch(*then_block, *else_block)
            }
            Terminator::Return(expr) => {
                discover(adj.take(), expr)?;
                WideCallTail::Return
            }
            Terminator::Unreachable if dead => WideCallTail::Dead,
            _ => return Err("wide original tail unsupported".into()),
        };
        tails.push(if dead { WideCallTail::Dead } else { tail });
    }
    if scratch != e.scratch_words {
        return Err("wide original expression scratch differs".into());
    }
    let block_end = |b: usize| e.block_offsets.get(b + 1).copied().unwrap_or(limit);
    let mut check_offsets = BTreeMap::new();
    for c in &e.check_sites {
        let k = (c.site.block, c.site.statement);
        if checks.remove(&k) != Some(c.site)
            || c.offset < e.block_offsets[c.site.block]
            || c.offset > block_end(c.site.block)
            || check_offsets.insert(k, c.offset).is_some()
        {
            return Err("wide exact original check site differs".into());
        }
    }
    if !checks.is_empty() {
        return Err("wide missing original checks".into());
    }
    let mut regions = vec![];
    for g in &e.guards {
        let k = (g.site.block, g.site.statement);
        let (s, kind) = guards.remove(&k).ok_or("wide extra original guard")?;
        let runtime = match kind {
            WidthGuardKind::Add | WidthGuardKind::Sub | WidthGuardKind::Mul => false,
            WidthGuardKind::Cast { lower, upper, .. } => lower.is_some() || upper.is_some(),
            _ => true,
        };
        if s != g.site
            || runtime != g.machine_guard
            || check_offsets.get(&k).is_none_or(|&n| n > g.start)
            || g.start < e.block_offsets[s.block]
            || g.end > block_end(s.block)
            || g.start > g.end
        {
            return Err("wide original guard region differs".into());
        }
        regions.push(WidthGuardRegion {
            start: g.start,
            end: g.end,
            kind,
        });
    }
    if !guards.is_empty() {
        return Err("wide missing original machine guards".into());
    }
    Ok(WideCallFunction {
        function: e.function,
        entry: f.entry,
        width: WidthGuardPlan {
            frame_bytes: e.frame_bytes as usize,
            block_offsets: e.block_offsets.clone(),
            trap_offset: e.trap_offset,
            guards: regions,
        },
        tails,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::o0::{Text, image, wide_direct::emit_wide_direct};
    use rable_semantics::model_linux_elf;
    use std::{fs, os::unix::fs::PermissionsExt};
    fn proof(src: &str) -> VerifiedProgram {
        let ast = rable_syntax::parse(src).unwrap();
        let m = rable_mir::lower(&ast).unwrap();
        let r = rable_logic::verify(&m);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    const ID: &str = "#[verified] #[total] fn identity(x:i8, yes:bool, other:u16)->i8 ensures{result==x}{return x;} #[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=-1;let u:u16=65535;return identity(x,true,u);}";
    const SHIFT: &str = "#[verified] #[total] fn shift(x:i8)->i8 ensures{result==x>>1}{let c:u64=1;return x>>c;} #[verified] #[total] fn helper(x:i8)->i8 ensures{result==x>>1}{return shift(x);} #[verified] #[total] fn main()->i8 ensures{result==-4}{let x:i8=-8;return helper(x);}";
    const SIX: &str = "#[verified] #[total] fn select(a:i8,b:i16,c:i32,d:i64,e:u8,f:u32)->i64 ensures{result==d}{return d;} #[verified] #[total] fn main()->i64 ensures{result==-9223372036854775808}{return select(-128,-32768,-2147483648,-9223372036854775808,255,4294967295);}";
    const DIV: &str = "#[verified] #[total] fn divide(x:i16)->i16 ensures{x != -7 || result == -2}{let d:i16=3;return x/d;} #[verified] #[total] fn main()->i16 ensures{result==-2}{return divide(-7);}";
    const REPEAT: &str = "#[verified] #[total] fn ident(x:u16)->u16 ensures{result==x}{return x;} #[verified] #[total] fn main()->u16 ensures{result==65535}{let x:u16=ident(255);return ident(65535);}";
    const SAME: &str = "#[verified] #[total] fn a(x:i8)->u64 ensures{result==42}{return 42;} #[verified] #[total] fn b(x:i8)->u64 ensures{result==42}{return 42;} #[verified] #[total] fn main()->u64 ensures{result==42}{let x:u64=a(-1);return b(-1);}";
    #[test]
    fn wide_direct_original_full_calls_and_old_backend() {
        for (src, want) in [
            (ID, u64::MAX),
            (SHIFT, (-4i8) as u64),
            (SIX, i64::MIN as u64),
            (DIV, (-2i16) as u64),
            (REPEAT, 65535),
            (SAME, 42),
        ] {
            let p = proof(src);
            let e = emit_wide_direct(&p).unwrap();
            let bytes = image(&Text::new(e.bytes.clone(), 0).unwrap()).unwrap();
            let a = validate_emission(&p, &bytes, &e).unwrap_or_else(|why| panic!("{src}: {why}"));
            assert_eq!(a.elf.exit_arg, want);
            let d = tempfile::Builder::new()
                .permissions(fs::Permissions::from_mode(0o700))
                .tempdir()
                .unwrap();
            let path = d.path().join("old-data");
            crate::emit_elf(&p, &path).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
            let old = model_linux_elf(&fs::read(path).unwrap(), FUEL).unwrap();
            assert_eq!(old.exit_arg, want);
        }
    }
    #[test]
    fn wide_same_result_wrong_call_argument_guard_rejected() {
        let p = proof(SAME);
        let mut e = emit_wide_direct(&p).unwrap();
        let at = e
            .bytes
            .windows(10)
            .position(|w| w[..2] == [0x48, 0xb8] && w[2..] == u64::MAX.to_le_bytes())
            .unwrap()
            + 2;
        e.bytes[at + 1..at + 8].fill(0);
        let b = image(&Text::new(e.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&b, FUEL).unwrap().exit_arg, 42);
        assert!(validate_emission(&p, &b, &e).is_err());
        let mut e = emit_wide_direct(&p).unwrap();
        let call = e.calls[0];
        let other = e.calls[1].callee;
        let target = e
            .functions
            .iter()
            .find(|f| f.function == other)
            .unwrap()
            .start;
        let delta = i32::try_from(target as i64 - call.offset as i64 - 5).unwrap();
        e.bytes[call.offset + 1..call.offset + 5].copy_from_slice(&delta.to_le_bytes());
        let b = image(&Text::new(e.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&b, FUEL).unwrap().exit_arg, 42);
        assert!(validate_emission(&p, &b, &e).is_err());
        let p = proof(SHIFT);
        let mut e = emit_wide_direct(&p).unwrap();
        let f = e
            .functions
            .iter()
            .find(|f| f.trap_offset.is_some())
            .unwrap();
        let at = f.start
            + e.bytes[f.start..f.end]
                .windows(3)
                .position(|w| w == [0x48, 0xd3, 0xf8])
                .unwrap();
        e.bytes[at + 2] = 0xe8;
        let b = image(&Text::new(e.bytes.clone(), 0).unwrap()).unwrap();
        assert!(validate_emission(&p, &b, &e).is_err());
        let e = emit_wide_direct(&p).unwrap();
        let (plan, _) = witness(&p, &e, None, ScalarTransport::Register6).unwrap();
        let b = image(&Text::new(e.bytes.clone(), 0).unwrap()).unwrap();
        assert!(rable_semantics::model_closed_o0_calls_elf(&b, FUEL, &plan).is_err());
        assert!(rable_semantics::execute_closed_o0_calls(p.program(), FUEL).is_err());
    }
    #[test]
    fn selected_sparse_identity_is_opt_in_and_exact() {
        let p = proof(
            "#[verified] #[total] fn unused()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn leaf(x:i16)->i16 ensures{result==x}{return x;} #[verified] #[total] fn chosen()->i16 ensures{result==-32768}{return leaf(-32768);}",
        );
        let e = super::super::wide_direct::finish_link(
            super::super::wide_direct::emit_selected_wide(&p, 2).unwrap(),
            2,
        )
        .unwrap();
        let b = image(&Text::new(e.bytes.clone(), 0).unwrap()).unwrap();
        let (plan, guards) = witness(&p, &e, Some("chosen"), ScalarTransport::Register6).unwrap();
        assert_eq!(plan.root, 2);
        assert_eq!(
            validate_selected_emission(&p, "chosen", &b, &e)
                .unwrap()
                .elf
                .exit_arg,
            (-32768i64) as u64
        );
        // The old contiguous observer is deliberately not broadened.
        assert!(model_closed_o0_wide_calls_elf(&b, FUEL, &plan, &guards).is_err());
        for wrong in [&[2, 1][..], &[0, 2], &[1, 1], &[1], &[1, 16]] {
            assert!(model_selected_o0_wide_calls_elf(&b, FUEL, &plan, &guards, wrong).is_err());
        }
        assert!(validate_selected_emission(&p, "unused", &b, &e).is_err());
    }
    #[test]
    fn stack8_actual_decoder_rejects_bad_ingress_outgoing_padding_and_old_route() {
        let p=proof("#[verified] #[total] fn leaf(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64)->u64 ensures{result==h}{return h;}
            #[verified] #[total] fn chosen()->u64 ensures{result==81}{return leaf(1,2,3,4,5,6,7,81);}");
        let e = super::super::wide_direct::finish_link(
            super::super::wide_direct::emit_selected_wide_stack8(&p, 1).unwrap(),
            1,
        )
        .unwrap();
        let image_of = |text: Vec<u8>| image(&Text::new(text, 0).unwrap()).unwrap();
        let b = image_of(e.bytes.clone());
        let (plan, guards) = witness(&p, &e, Some("chosen"), ScalarTransport::Stack8).unwrap();
        let ids = [0, 1];
        assert_eq!(
            model_selected_o0_stack8_calls_elf(&b, FUEL, &plan, &guards, &ids)
                .unwrap()
                .elf
                .exit_arg,
            81
        );
        assert!(model_selected_o0_wide_calls_elf(&b, FUEL, &plan, &guards, &ids).is_err());
        assert!(execute_selected_o0_wide_calls(p.program(), "chosen", FUEL).is_err());
        let leaf = e.functions.iter().find(|f| f.function == 0).unwrap();
        let ingress = leaf.start
            + e.bytes[leaf.start..leaf.end]
                .windows(7)
                .position(|w| w == [0x48, 0x8b, 0x85, 16, 0, 0, 0])
                .unwrap();
        for bad in [0, 8, 24, 32] {
            let mut raw = e.bytes.clone();
            raw[ingress + 3] = bad;
            assert!(
                model_selected_o0_stack8_calls_elf(&image_of(raw), FUEL, &plan, &guards, &ids)
                    .is_err()
            );
        }
        let root = &e.functions[0];
        let displacement = -(root.frame_bytes as i32);
        let mut pattern = vec![0x48, 0x89, 0x85];
        pattern.extend(displacement.to_le_bytes());
        let outgoing = root.start
            + e.bytes[root.start..root.end]
                .windows(7)
                .position(|w| w == pattern)
                .unwrap();
        for bad in [displacement + 8, displacement - 8, -8] {
            let mut raw = e.bytes.clone();
            raw[outgoing + 3..outgoing + 7].copy_from_slice(&bad.to_le_bytes());
            assert!(
                model_selected_o0_stack8_calls_elf(&image_of(raw), FUEL, &plan, &guards, &ids)
                    .is_err()
            );
        }
        let mut wrong = plan.clone();
        wrong.functions[0].frame_bytes -= 16;
        assert!(model_selected_o0_stack8_calls_elf(&b, FUEL, &wrong, &guards, &ids).is_err());
    }
    #[test]
    fn ordinary_stack32_actual_mutated_ingress_outgoing_and_sparse_ids_reject() {
        let params = (0..32)
            .map(|i| format!("a{i}:u64"))
            .collect::<Vec<_>>()
            .join(",");
        let args = (1..=32)
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let p = proof(&format!(
            "#[verified] #[total] fn leaf({params})->u64 ensures{{result==a31}}{{return a31;}}
             #[verified] #[total] fn main()->u64 ensures{{result==32}}{{return leaf({args});}}"
        ));
        let e = super::super::wide_direct::emit_wide_direct_stack32(&p).unwrap();
        let image_of = |text: Vec<u8>| image(&Text::new(text, 0).unwrap()).unwrap();
        let b = image_of(e.bytes.clone());
        assert_eq!(e.entry, 1);
        let retained = super::super::advanced_artifact::WideCandidate::build_stack32(&p).unwrap();
        assert_eq!(retained.bytes(), b);
        assert!(retained.check_stack32_binding(&p).is_ok());
        assert!(retained.check_binding(&p).is_err());
        assert_eq!(
            validate_closed_stack32_emission(&p, &b, &e)
                .unwrap()
                .elf
                .exit_arg,
            32
        );
        assert!(validate_emission(&p, &b, &e).is_err());
        let (plan, guards) = witness(&p, &e, None, ScalarTransport::Stack32).unwrap();
        assert_eq!(plan.root, 1);
        assert_eq!(
            model_closed_o0_stack32_calls_elf(&b, FUEL, &plan, &guards)
                .unwrap()
                .elf
                .exit_arg,
            32
        );
        assert!(model_closed_o0_wide_calls_elf(&b, FUEL, &plan, &guards).is_err());
        // Direct independent machine decoder challenges: do not compare a
        // mutated image to freshly lowered bytes (that would trivially fail).
        let leaf = e.functions.iter().find(|f| f.function == 0).unwrap();
        let ingress = leaf.start
            + e.bytes[leaf.start..leaf.end]
                .windows(7)
                .position(|w| w == [0x48, 0x8b, 0x85, 216, 0, 0, 0])
                .unwrap();
        for bad in [0i32, 8, 208, 224, -8] {
            let mut raw = e.bytes.clone();
            raw[ingress + 3..ingress + 7].copy_from_slice(&bad.to_le_bytes());
            assert!(
                model_closed_o0_stack32_calls_elf(&image_of(raw), FUEL, &plan, &guards).is_err()
            );
        }
        let root = &e.functions[0];
        let displacement = -(root.frame_bytes as i32) + 25 * 8;
        let mut pattern = vec![0x48, 0x89, 0x85];
        pattern.extend(displacement.to_le_bytes());
        let outgoing = root.start
            + e.bytes[root.start..root.end]
                .windows(7)
                .position(|w| w == pattern)
                .unwrap();
        for bad in [displacement - 8, displacement + 8, -8] {
            let mut raw = e.bytes.clone();
            raw[outgoing + 3..outgoing + 7].copy_from_slice(&bad.to_le_bytes());
            assert!(
                model_closed_o0_stack32_calls_elf(&image_of(raw), FUEL, &plan, &guards).is_err()
            );
        }
        let mut sparse = plan.clone();
        sparse.functions[1].function = 3;
        assert!(model_closed_o0_stack32_calls_elf(&b, FUEL, &sparse, &guards).is_err());
    }

    #[test]
    fn stack32_actual_last_ingress_outgoing_bounds_and_old_observers_reject() {
        let params = (0..32)
            .map(|i| format!("a{i}:u64"))
            .collect::<Vec<_>>()
            .join(",");
        let args = (1..=32)
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let p = proof(&format!(
            "#[verified] #[total] fn leaf({params})->u64 ensures{{result==a31}}{{return a31;}}
            #[verified] #[total] fn chosen()->u64 ensures{{result==32}}{{return leaf({args});}}"
        ));
        let e = super::super::wide_direct::finish_link(
            super::super::wide_direct::emit_selected_wide_stack32(&p, 1).unwrap(),
            1,
        )
        .unwrap();
        let image_of = |text: Vec<u8>| image(&Text::new(text, 0).unwrap()).unwrap();
        let b = image_of(e.bytes.clone());
        let (plan, guards) = witness(&p, &e, Some("chosen"), ScalarTransport::Stack32).unwrap();
        let ids = [0, 1];
        assert_eq!(
            model_selected_o0_stack32_calls_elf(&b, FUEL, &plan, &guards, &ids)
                .unwrap()
                .elf
                .exit_arg,
            32
        );
        assert!(model_selected_o0_stack8_calls_elf(&b, FUEL, &plan, &guards, &ids).is_err());
        assert!(model_selected_o0_wide_calls_elf(&b, FUEL, &plan, &guards, &ids).is_err());
        assert!(execute_selected_o0_stack8_calls(p.program(), "chosen", FUEL).is_err());
        let leaf = e.functions.iter().find(|f| f.function == 0).unwrap();
        let ingress = leaf.start
            + e.bytes[leaf.start..leaf.end]
                .windows(7)
                .position(|w| w == [0x48, 0x8b, 0x85, 216, 0, 0, 0])
                .unwrap();
        for bad in [0i32, 8, 208, 224, -8] {
            let mut raw = e.bytes.clone();
            raw[ingress + 3..ingress + 7].copy_from_slice(&bad.to_le_bytes());
            assert!(
                model_selected_o0_stack32_calls_elf(&image_of(raw), FUEL, &plan, &guards, &ids)
                    .is_err()
            );
        }
        let root = &e.functions[0];
        let displacement = -(root.frame_bytes as i32) + 25 * 8;
        let mut pattern = vec![0x48, 0x89, 0x85];
        pattern.extend(displacement.to_le_bytes());
        let outgoing = root.start
            + e.bytes[root.start..root.end]
                .windows(7)
                .position(|w| w == pattern)
                .unwrap();
        for bad in [displacement - 8, displacement + 8, -8] {
            let mut raw = e.bytes.clone();
            raw[outgoing + 3..outgoing + 7].copy_from_slice(&bad.to_le_bytes());
            assert!(
                model_selected_o0_stack32_calls_elf(&image_of(raw), FUEL, &plan, &guards, &ids)
                    .is_err()
            );
        }
        let mut wrong = plan.clone();
        wrong.functions[0].frame_bytes -= 16;
        assert!(model_selected_o0_stack32_calls_elf(&b, FUEL, &wrong, &guards, &ids).is_err());
        // Verify the narrow assembler ingress cannot address the return
        // PC, any 33rd word or position beyond the exact formal arity.
        let mut a = super::super::asm::Assembler::new();
        a.prologue(super::super::asm::FrameLayout::new(0).unwrap())
            .unwrap();
        for (i, n) in [(0, 32), (5, 32), (31, 31), (32, 32), (31, 33)] {
            assert!(a.load_internal_wide_stack_word(i, n).is_err());
        }
    }
}
