//! Independent source/model comparison for exact private direct-call O0.
//! No assembler helpers or lowering plans construct expected values.
use super::direct::DirectArtifact;
use rable_logic::VerifiedProgram;
use rable_mir::{Statement, Ty};
use rable_semantics::{
    O0CallSiteId, O0MachineCall, O0MachineFunction, O0MachineObservation, O0MachinePlan,
    O0WordKind, Outcome, compare_model_return, execute, execute_closed_o0_calls,
    execute_selected_o0_calls, model_closed_o0_calls_elf,
};
use std::collections::{BTreeMap, BTreeSet};
const FUEL: u64 = 100_000;

fn kind(t: &Ty) -> Result<O0WordKind, String> {
    match t {
        Ty::U64 => Ok(O0WordKind::U64),
        Ty::Bool => Ok(O0WordKind::Bool),
        _ => Err("direct O0 non-scalar type in independent source witness".into()),
    }
}
fn witness(proof: &VerifiedProgram, candidate: &DirectArtifact) -> Result<O0MachinePlan, String> {
    candidate.check_binding(proof)?;
    witness_for(proof, candidate, None)
}
fn witness_for(
    proof: &VerifiedProgram,
    candidate: &DirectArtifact,
    selected: Option<&str>,
) -> Result<O0MachinePlan, String> {
    candidate.check_binding_for(proof, selected)?;
    if candidate.program() != proof.program() {
        return Err("direct O0 witness wrong original MIR".into());
    }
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
    let root = *names
        .get(selected.unwrap_or("main"))
        .ok_or("original entry absent")?;
    if !source[root].params.is_empty() {
        return Err("entry parameters absent from initial subset".into());
    }
    let mut live = BTreeMap::new();
    let mut staging = vec![0; source.len()];
    let mut edges = vec![BTreeSet::new(); source.len()];
    let mut types = vec![];
    for (id, f) in source.iter().enumerate() {
        if !f.verified
            || !f.total
            || f.params.len() > 6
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
        types.push((local_types, result));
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
                        || *dest >= f.locals.len()
                        || f.locals[*dest].ty != g.ret
                        || args.len() != g.params.len()
                        || args.len() > 6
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
    if depths.contains(&0) {
        return Err("disconnected direct O0 source function".into());
    }
    let mut functions = Vec::new();
    for e in candidate.entries() {
        let f = source
            .get(e.function)
            .ok_or("direct O0 unknown function witness")?;
        let (locals, result) = &types[e.function];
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
    for c in candidate.calls() {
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
    if !live.is_empty() || functions.len() != source.len() {
        return Err("direct O0 machine/source witness missing call or function".into());
    }
    Ok(O0MachinePlan {
        root,
        functions,
        calls,
    })
}
fn compare(
    proof: &VerifiedProgram,
    bytes: &[u8],
    plan: &O0MachinePlan,
) -> Result<O0MachineObservation, String> {
    compare_for(proof, bytes, plan, None)
}
fn compare_for(
    proof: &VerifiedProgram,
    bytes: &[u8],
    plan: &O0MachinePlan,
    selected: Option<&str>,
) -> Result<O0MachineObservation, String> {
    let (value, events) = match selected {
        None => execute_closed_o0_calls(proof.program(), FUEL)?,
        Some(entry) => execute_selected_o0_calls(proof.program(), entry, FUEL)?,
    };
    let independent = execute(proof.program(), selected.unwrap_or("main"), &[], FUEL);
    if independent != Outcome::Returned(value) {
        return Err("direct O0 independent source trace root differs".into());
    }
    let actual = model_closed_o0_calls_elf(bytes, FUEL, plan)?;
    compare_model_return(&independent, &actual.elf)?;
    if actual.elf.exit != actual.elf.exit_arg as u8 || actual.events != events {
        return Err(format!(
            "direct O0 actual source call/return/destination trace differs: expected {events:?}; got {:?}",
            actual.events
        ));
    }
    Ok(actual)
}
pub(super) fn validate(
    proof: &VerifiedProgram,
    candidate: &DirectArtifact,
) -> Result<O0MachineObservation, String> {
    let plan = witness(proof, candidate)?;
    compare(proof, candidate.bytes(), &plan)
}

/// Compare an independent model of actual serialized object text in its
/// fixed test envelope, with the original selected source and call plan.
#[cfg(test)]
pub(super) fn validate_selected_image(
    proof: &VerifiedProgram,
    candidate: &DirectArtifact,
    entry: &str,
    actual_image: &[u8],
) -> Result<O0MachineObservation, String> {
    let plan = witness_for(proof, candidate, Some(entry))?;
    compare_for(proof, actual_image, &plan, Some(entry))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::o0::direct::build_direct_candidate;
    use rable_semantics::{Value, model_linux_elf};
    use std::{fs, os::unix::fs::PermissionsExt};
    fn proof(src: &str) -> VerifiedProgram {
        let ast = rable_syntax::parse(src).unwrap();
        let p = rable_mir::lower(&ast).unwrap();
        let r = rable_logic::verify(&p);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    const SAME: &str = "#[verified] #[total] fn a(x:u64)->u64 ensures{result==42}{return 42;} #[verified] #[total] fn b(x:u64)->u64 ensures{result==42}{return 42;} #[verified] #[total] fn main()->u64 ensures{result==42}{let x:u64=a(298);let y:u64=b(7);return y;}";
    const SIX: &str = "#[verified] #[total] fn choose(a:u64,b:bool,c:u64,d:bool,e:u64,f:u64)->u64 ensures{!(b && !d) || result==f} {if b && !d {return f;} return a;} #[verified] #[total] fn main()->u64 ensures{result==42}{return choose(298,true,17,false,99,42);}";
    const BOOL: &str = "#[verified] #[total] fn flag(x:bool)->bool ensures{result==x}{return x;} #[verified] #[total] fn main()->u64 ensures{result==42}{let yes:bool=flag(true);if yes{return 42;}return 0;}";
    const DEAD: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{if true{return 42;}else{return helper();}} #[verified] #[total] fn helper()->u64 ensures{result==5}{return 5;}";
    const ID: &str = "#[verified] #[total] fn identity(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn main()->u64 ensures{result==298}{return identity(298);}";
    const NESTED: &str = "#[verified] #[total] fn ident(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn middle(x:u64)->u64 ensures{result==x}{let saved:u64=x;let y:u64=ident(x);if y==saved{return y;}return saved;} #[verified] #[total] fn main()->u64 ensures{result==298}{let a:u64=middle(298);let b:u64=middle(a);return b;}";
    #[test]
    fn private_direct_calls_exact_source_machine_baseline_without_launch() {
        for (src, want, depth) in [
            (ID, 298, 2),
            (SIX, 42, 2),
            (NESTED, 298, 3),
            (SAME, 42, 2),
            (DEAD, 42, 1),
            (BOOL, 42, 2),
        ] {
            let proof = proof(src);
            let candidate = build_direct_candidate(&proof).unwrap();
            let before = candidate.bytes().to_vec();
            let actual = validate(&proof, &candidate).unwrap_or_else(|why| panic!("{src}: {why}"));
            assert_eq!(actual.elf.exit_arg, want);
            assert_eq!(actual.max_depth, depth);
            let dir = tempfile::Builder::new()
                .permissions(fs::Permissions::from_mode(0o700))
                .tempdir()
                .unwrap();
            let path = dir.path().join("baseline-model-only");
            crate::emit_elf(&proof, &path).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
            let bytes = fs::read(&path).unwrap();
            let old = model_linux_elf(&bytes, FUEL).unwrap();
            compare_model_return(&Outcome::Returned(Value::U64(want)), &old).unwrap();
            assert_eq!(
                (actual.elf.exit_arg, actual.elf.exit),
                (old.exit_arg, old.exit)
            );
            assert_eq!(candidate.bytes(), before);
            assert_eq!(fs::read(path).unwrap(), bytes);
        }
    }
    #[test]
    fn same_final_result_wrong_target_argument_and_destination_are_rejected() {
        let proof = proof(SAME);
        let candidate = build_direct_candidate(&proof).unwrap();
        let plan = witness(&proof, &candidate).unwrap();
        let actual = validate(&proof, &candidate).unwrap();
        assert_eq!(actual.elf.exit_arg, 42);
        let first = &plan.calls[0];
        let alternative = &plan.calls[1];
        assert_ne!(first.site.callee, alternative.site.callee);
        let target = plan
            .functions
            .iter()
            .find(|f| f.function == alternative.site.callee)
            .unwrap()
            .start;
        let mut wrong = candidate.bytes().to_vec();
        let at = 193 + first.offset;
        let delta = i32::try_from(target as i64 - first.offset as i64 - 5).unwrap();
        wrong[at + 1..at + 5].copy_from_slice(&delta.to_le_bytes());
        assert_eq!(model_linux_elf(&wrong, FUEL).unwrap().exit_arg, 42);
        assert!(compare(&proof, &wrong, &plan).is_err());
        // Rewrite only an original literal high byte; correct final root value
        // still equals 42, actual ABI argument and independent source trace differ.
        let mut wrong_arg = candidate.bytes().to_vec();
        let indices = wrong_arg[193..]
            .windows(10)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0] == 0x48 && (0xb8..=0xb9).contains(&w[1]) && w[2..] == 298u64.to_le_bytes())
                    .then_some(193 + i + 2)
            })
            .collect::<Vec<_>>();
        assert_eq!(indices.len(), 1);
        wrong_arg[indices[0] + 1] = 0;
        let observed = model_closed_o0_calls_elf(&wrong_arg, FUEL, &plan).unwrap();
        assert_eq!(observed.elf.exit_arg, 42);
        assert_ne!(observed.events, actual.events);
        assert!(compare(&proof, &wrong_arg, &plan).is_err());
        let mut wrong_slot = candidate.bytes().to_vec();
        wrong_slot[at + 8] ^= 8;
        assert!(compare(&proof, &wrong_slot, &plan).is_err());
        // Static parameter-home, frame extent, and return sequence mutants
        // fail regardless of whether a different valid stack offset exists.
        let callee = plan
            .functions
            .iter()
            .find(|f| f.function == first.site.callee)
            .unwrap();
        let home = 193 + callee.start + if callee.frame_bytes == 0 { 4 } else { 11 };
        let mut wrong_home = candidate.bytes().to_vec();
        wrong_home[home + 3] ^= 8;
        assert!(compare(&proof, &wrong_home, &plan).is_err());
        let mut wrong_frame = plan.clone();
        wrong_frame.functions[0].frame_bytes += 16;
        assert!(compare(&proof, candidate.bytes(), &wrong_frame).is_err());
        validate(&proof, &candidate).unwrap();
    }
}
