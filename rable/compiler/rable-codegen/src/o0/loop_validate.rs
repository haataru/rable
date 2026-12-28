//! Independent original ranked CFG, actual decoded edge chronology and full
//! scalar return validation. Does not use the ranked planner as an oracle.
use super::width_emit::{LoopEdgeKind, LoopEmission};
use super::width_validate;
use rable_logic::VerifiedProgram;
use rable_mir::Terminator;
#[cfg(test)]
use rable_semantics::ElfObservation;
use rable_semantics::{
    O0LoopEdge, O0LoopEdgeKind, O0LoopMachinePlan, O0LoopObservation, Outcome,
    compare_model_return, execute, execute_closed_o0_loop, model_closed_o0_loop_elf,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
const FUEL: u64 = 100_000;
type Edge = (usize, usize);
fn source_witness(
    proof: &VerifiedProgram,
    emission: &LoopEmission,
) -> Result<O0LoopMachinePlan, String> {
    let [f] = proof.program().functions.as_slice() else {
        return Err("loop original single root required".into());
    };
    let width = width_validate::guard_witness(proof, &emission.width)?;
    let n = f.blocks.len();
    if !(1..=256).contains(&n) || f.entry >= n {
        return Err("loop original CFG size/entry differs".into());
    }
    let live = (0..n)
        .filter(|&b| !proof.block_unreachable(&f.name, b))
        .collect::<BTreeSet<_>>();
    if !live.contains(&f.entry) {
        return Err("loop original entry proof-dead".into());
    }
    let dead = (0..n).filter(|id| !live.contains(id)).collect::<Vec<_>>();
    let mut source_edges = BTreeMap::new();
    let mut successors = vec![BTreeSet::new(); n];
    let mut predecessors = successors.clone();
    for &from in &live {
        let expected = match &f.blocks[from].terminator {
            Terminator::Goto(to) => vec![(O0LoopEdgeKind::Jump, *to)],
            Terminator::Branch {
                then_block,
                else_block,
                ..
            } => vec![
                (O0LoopEdgeKind::BranchTrue, *then_block),
                (O0LoopEdgeKind::BranchFalse, *else_block),
            ],
            Terminator::Return(_) => vec![],
            Terminator::Unreachable => return Err("loop original reachable trap".into()),
        };
        for (kind, to) in expected {
            if to >= n || source_edges.insert((from, kind), to).is_some() {
                return Err("loop original edge target/identity differs".into());
            }
            if live.contains(&to) {
                successors[from].insert(to);
                predecessors[to].insert(from);
            }
        }
    }
    let mut reached = BTreeSet::new();
    let mut queue = VecDeque::from([f.entry]);
    while let Some(b) = queue.pop_front() {
        if reached.insert(b) {
            queue.extend(successors[b].iter().copied());
        }
    }
    if reached != live {
        return Err("loop disconnected original live block".into());
    }
    // Independently compute live dominators, not using the ranked planner.
    let mut dom = vec![BTreeSet::new(); n];
    for &b in &live {
        dom[b] = if b == f.entry {
            BTreeSet::from([b])
        } else {
            live.clone()
        };
    }
    loop {
        let mut changed = false;
        for &b in &live {
            if b == f.entry {
                continue;
            }
            let mut next = live.clone();
            for &p in &predecessors[b] {
                next = next.intersection(&dom[p]).copied().collect();
            }
            next.insert(b);
            if dom[b] != next {
                dom[b] = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut backs = BTreeSet::<Edge>::new();
    for &from in &live {
        for &to in &successors[from] {
            if dom[from].contains(&to) {
                backs.insert((from, to));
            }
        }
    }
    let mut original_headers = BTreeMap::new();
    for (id, b) in f.blocks.iter().enumerate() {
        if b.decreases.is_some() {
            let from = backs
                .iter()
                .filter_map(|&(from, to)| (to == id).then_some(from))
                .collect::<Vec<_>>();
            original_headers.insert(id, (!live.contains(&id), from));
        }
    }
    if original_headers.is_empty()
        || backs
            .iter()
            .any(|&(_, to)| !original_headers.contains_key(&to))
    {
        return Err("loop live natural backedge lacks an exact ranked source header".into());
    }
    // Removing only the natural ranked backedges must leave a live DAG.
    let mut incoming = vec![0usize; n];
    for &from in &live {
        for &to in &successors[from] {
            if !backs.contains(&(from, to)) {
                incoming[to] += 1;
            }
        }
    }
    let mut queue = live
        .iter()
        .copied()
        .filter(|&b| incoming[b] == 0)
        .collect::<VecDeque<_>>();
    let mut count = 0;
    while let Some(from) = queue.pop_front() {
        count += 1;
        for &to in &successors[from] {
            if !backs.contains(&(from, to)) {
                incoming[to] -= 1;
                if incoming[to] == 0 {
                    queue.push_back(to);
                }
            }
        }
    }
    if count != live.len() {
        return Err("loop irreducible or unranked live cycle".into());
    }
    for h in &emission.headers {
        if original_headers.remove(&h.block) != Some((h.dead, h.backedges.clone())) {
            return Err("loop emitted ranked header/backedge identity differs".into());
        }
    }
    if !original_headers.is_empty() {
        return Err("loop missing original ranked header".into());
    }
    let mut edges = Vec::new();
    for e in &emission.edges {
        let kind = match e.kind {
            LoopEdgeKind::Jump => O0LoopEdgeKind::Jump,
            LoopEdgeKind::BranchTrue => O0LoopEdgeKind::BranchTrue,
            LoopEdgeKind::BranchFalse => O0LoopEdgeKind::BranchFalse,
        };
        if source_edges.remove(&(e.from, kind)) != Some(e.to) {
            return Err("loop emitted source edge differs".into());
        }
        edges.push(O0LoopEdge {
            from: e.from,
            to: e.to,
            offset: e.offset,
            kind,
        });
    }
    if !source_edges.is_empty() {
        return Err("loop missing original source edge".into());
    }
    Ok(O0LoopMachinePlan {
        width,
        entry: f.entry,
        dead,
        edges,
    })
}
fn compare(
    proof: &VerifiedProgram,
    bytes: &[u8],
    plan: &O0LoopMachinePlan,
) -> Result<O0LoopObservation, String> {
    let (value, events) = execute_closed_o0_loop(proof.program(), FUEL)?;
    let original = execute(proof.program(), "main", &[], FUEL);
    if original != Outcome::Returned(value) {
        return Err("loop independently traced source return differs".into());
    }
    let actual = model_closed_o0_loop_elf(bytes, FUEL, plan)?;
    compare_model_return(&original, &actual.elf)?;
    if actual.elf.exit != actual.elf.exit_arg as u8 || actual.events != events {
        return Err(format!(
            "loop actual original source block/edge trace differs: expected {events:?}; got {:?}",
            actual.events
        ));
    }
    Ok(actual)
}
/// Private validation seam; caller retains sealed original MIR and exact
/// linked bytes. Fuel exhaustion is never counted as a comparison success.
pub(super) fn observe_emission(
    proof: &VerifiedProgram,
    bytes: &[u8],
    emission: &LoopEmission,
) -> Result<O0LoopObservation, String> {
    let plan = source_witness(proof, emission)?;
    let ordinary = width_validate::validate_emission(proof, bytes, &emission.width)?;
    let actual = compare(proof, bytes, &plan)?;
    if actual.elf != ordinary {
        return Err(
            "loop full observation disagrees with existing independent scalar decoder".into(),
        );
    }
    Ok(actual)
}

#[cfg(test)]
pub(super) fn validate_emission(
    proof: &VerifiedProgram,
    bytes: &[u8],
    emission: &LoopEmission,
) -> Result<ElfObservation, String> {
    observe_emission(proof, bytes, emission).map(|observation| observation.elf)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::o0::{Text, image, width_emit::emit_loop_width};
    use rable_semantics::{Value, model_linux_elf};
    use std::{fs, os::unix::fs::PermissionsExt};
    fn proof(src: &str) -> VerifiedProgram {
        let ast = rable_syntax::parse(src).unwrap();
        let p = rable_mir::lower(&ast).unwrap();
        let r = rable_logic::verify(&p);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    fn candidate(p: &VerifiedProgram) -> (LoopEmission, Vec<u8>) {
        let e = emit_loop_width(p).unwrap();
        let bytes = image(&Text::new(e.width.bytes.clone(), 0).unwrap()).unwrap();
        (e, bytes)
    }
    const WHILE: &str = "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}";
    const FOR: &str = "#[verified] #[total] fn main()->i8 ensures{result==42}{for i:i8 in -2..2 {if i==0 {continue;} if i==1 {break;} let k:i8=i;}return 42;}";
    const REVERSED: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{for i:i8 in 2..-2 {let k:i8=i;}return 42;}";
    const ZERO: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{while false invariant{true} decreases{0} {let k:u64=1;}return 42;}";
    const SKIP: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return 42;}";
    const NESTED: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut x:u64=0;while x<2 invariant{x<=2} decreases{2-x}{let mut y:u64=0;while y<2 invariant{x<2 && y<=2} decreases{2-y}{y=y+1;}x=x+1;}return 42;}";
    #[test]
    fn fixed_ranked_loop_actual_edge_chronology_and_full_source_baseline() {
        for (src, want, nontrivial) in [
            (WHILE, 3, true),
            (FOR, 42, true),
            (REVERSED, 42, false),
            (ZERO, 42, false),
            (SKIP, 42, true),
            (NESTED, 42, true),
        ] {
            let p = proof(src);
            let (e, bytes) = candidate(&p);
            let a = validate_emission(&p, &bytes, &e).unwrap_or_else(|why| panic!("{src}: {why}"));
            assert_eq!(a.exit_arg, want);
            let retained = crate::o0::loop_artifact::build_loop_candidate(&p).unwrap();
            retained.check_binding(&p).unwrap();
            assert_eq!(retained.bytes(), bytes);
            assert_eq!(
                validate_emission(&p, retained.bytes(), retained.emission()).unwrap(),
                a
            );
            let plan = source_witness(&p, &e).unwrap();
            let actual = compare(&p, &bytes, &plan).unwrap();
            let back = e
                .headers
                .iter()
                .flat_map(|h| h.backedges.iter().map(move |&from| (from, h.block)))
                .collect::<BTreeSet<_>>();
            assert_eq!(actual.events.iter().any(|ev|matches!(ev,rable_semantics::O0LoopEvent::Edge{from,to,..} if back.contains(&(*from,*to)))),nontrivial);
            let dir = tempfile::Builder::new()
                .permissions(fs::Permissions::from_mode(0o700))
                .tempdir()
                .unwrap();
            let path = dir.path().join("loop-baseline-model-only");
            crate::emit_elf(&p, &path).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
            let old_bytes = fs::read(&path).unwrap();
            let old = model_linux_elf(&old_bytes, FUEL).unwrap();
            let expected = if src == FOR {
                Outcome::Returned(Value::I8(42))
            } else {
                Outcome::Returned(Value::U64(want))
            };
            compare_model_return(&expected, &old).unwrap();
            assert_eq!((a.exit_arg, a.exit), (old.exit_arg, old.exit));
            assert_eq!(fs::read(path).unwrap(), old_bytes);
        }
    }
    #[test]
    fn skipped_loop_same_final_value_wrong_edge_rank_and_fuel_are_rejected() {
        let p = proof(SKIP);
        let (e, bytes) = candidate(&p);
        let plan = source_witness(&p, &e).unwrap();
        let original = compare(&p, &bytes, &plan).unwrap();
        assert_eq!(original.elf.exit_arg, 42);
        let mut skipped = bytes.clone();
        let at = 193
            + skipped[193..]
                .windows(10)
                .position(|w| w[..2] == [0x48, 0xb8] && w[2..] == 3u64.to_le_bytes())
                .unwrap()
            + 2;
        skipped[at] = 0;
        let changed = model_closed_o0_loop_elf(&skipped, FUEL, &plan).unwrap();
        assert_eq!(changed.elf.exit_arg, 42);
        assert_ne!(changed.events, original.events);
        assert!(compare(&p, &skipped, &plan).is_err());
        let mut wrong = plan.clone();
        let first = &mut wrong.edges[0];
        first.to = (first.to + 1) % wrong.width.block_offsets.len();
        assert!(compare(&p, &bytes, &wrong).is_err());
        // Rewrite the actual backward source edge to the original Return
        // block. This still returns 42 but must fail exact source/PC identity.
        let header = &e.headers[0];
        let back = plan
            .edges
            .iter()
            .find(|edge| {
                edge.to == header.block
                    && header.backedges.contains(&edge.from)
                    && edge.kind == O0LoopEdgeKind::Jump
            })
            .unwrap();
        let return_block = p.program().functions[0]
            .blocks
            .iter()
            .position(|b| matches!(b.terminator, Terminator::Return(_)))
            .unwrap();
        let target = plan.width.block_offsets[return_block];
        let mut wrong_binary = bytes.clone();
        let delta = i32::try_from(target as i64 - back.offset as i64 - 5).unwrap();
        wrong_binary[193 + back.offset + 1..193 + back.offset + 5]
            .copy_from_slice(&delta.to_le_bytes());
        assert_eq!(model_linux_elf(&wrong_binary, FUEL).unwrap().exit_arg, 42);
        assert!(compare(&p, &wrong_binary, &plan).is_err());
        let mut wrong_rank = emit_loop_width(&p).unwrap();
        wrong_rank.headers[0].backedges.clear();
        assert!(source_witness(&p, &wrong_rank).is_err());
        assert!(model_closed_o0_loop_elf(&bytes, 1, &plan).is_err());
        assert!(execute_closed_o0_loop(p.program(), 1).is_err());
        validate_emission(&p, &bytes, &e).unwrap();
    }
}
