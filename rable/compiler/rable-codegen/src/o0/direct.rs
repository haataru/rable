//! Separate private direct-call O0 artifact gate. The accepted single-main
//! route is unchanged. The retained metadata is a proposed static witness,
//! not a decoded instruction inventory, general validation or host authority.
use super::{Text, direct_abi::DirectAbiPlan, elf, payload};
use rable_logic::VerifiedProgram;
use rable_mir::{Place, Program, Statement, Terminator};
use std::collections::{BTreeMap, BTreeSet};

const MAX_FUNCTIONS: usize = 16;
const MAX_CALL_SITES: usize = 4096;
const MAX_DEPTH: usize = 8;
const MAX_CHAIN_BYTES: usize = 32 * 1024;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct FunctionEntry {
    pub(super) function: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) frame_bytes: u32,
    pub(super) scratch_words: usize,
}

/// Offset is the E8 opcode in the exact combined raw text; next instruction
/// is the mandatory result commit to the source destination local.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct DirectCallSite {
    pub(super) caller: usize,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) callee: usize,
    pub(super) offset: usize,
}

#[derive(Debug)]
pub(super) struct DirectText {
    text: Text,
    entries: Vec<FunctionEntry>,
    calls: Vec<DirectCallSite>,
}
impl DirectText {
    pub(super) fn new(
        bytes: Vec<u8>,
        entries: Vec<FunctionEntry>,
        calls: Vec<DirectCallSite>,
    ) -> Result<Self, String> {
        if !(2..=MAX_FUNCTIONS).contains(&entries.len()) || calls.len() > MAX_CALL_SITES {
            return Err("direct O0 function/site catalog outside private bounds".into());
        }
        Ok(Self {
            text: Text::new(bytes, 0)?,
            entries,
            calls,
        })
    }

    /// Check real source topology, proof-owned checks and local/branch
    /// identities independently of the linked machine address witnesses.
    fn check_source(proof: &VerifiedProgram) -> Result<(), String> {
        if !(2..=MAX_FUNCTIONS).contains(&proof.program().functions.len()) {
            return Err("direct O0 requires a closed multi-function program".into());
        }
        for f in &proof.program().functions {
            if f.locals.len() > super::MAX_LOCALS
                || f.blocks.len() > super::MAX_BLOCKS
                || f.entry >= f.blocks.len()
            {
                return Err("direct O0 source frame/block bound exceeded".into());
            }
            let mut statements = 0usize;
            for (id, block) in f.blocks.iter().enumerate() {
                statements = statements
                    .checked_add(block.statements.len())
                    .ok_or("direct O0 source statement count overflow")?;
                if statements > super::MAX_STATEMENTS {
                    return Err("direct O0 source statement bound exceeded".into());
                }
                for statement in &block.statements {
                    match statement {
                        // Every stored call, including dead sites, is checked
                        // against the ABI catalog below. Dead sites emit no CALL.
                        Statement::Call { .. } => {}
                        Statement::Assign {
                            place: Place::Local(local),
                            value,
                        } if f.locals.get(*local).is_some_and(|l| l.ty == value.ty) => {}
                        Statement::Assign { .. } => {
                            return Err("direct O0 aggregate or invalid source place".into());
                        }
                        Statement::Check { id: check, .. }
                            if proof.check_proved(&f.name, *check)
                                || proof.block_unreachable(&f.name, id) => {}
                        Statement::Check { .. } => {
                            return Err("direct O0 actual runtime check not proved".into());
                        }
                    }
                }
                match &block.terminator {
                    Terminator::Goto(to) if *to < f.blocks.len() => {}
                    Terminator::Branch {
                        condition,
                        then_block,
                        else_block,
                    } if condition.ty == rable_mir::Ty::Bool
                        && *then_block < f.blocks.len()
                        && *else_block < f.blocks.len() => {}
                    Terminator::Return(e) if e.ty == f.ret => {}
                    Terminator::Unreachable if proof.block_unreachable(&f.name, id) => {}
                    _ => return Err("direct O0 unsupported source terminator".into()),
                }
            }
        }
        Ok(())
    }

    fn check_binding_for(
        &self,
        proof: &VerifiedProgram,
        selected: Option<&str>,
    ) -> Result<(), String> {
        Self::check_source(proof)?;
        let count = proof.program().functions.len();
        if self.entries.len() != count {
            return Err("direct O0 missing or extra function entry".into());
        }
        let mut by_function = BTreeMap::new();
        let mut scratch_words = vec![0; count];
        let mut at = 0usize;
        for entry in &self.entries {
            if entry.function >= count
                || entry.start != at
                || entry.end <= entry.start
                || entry.end > self.text.bytes.len()
                || entry.scratch_words > super::MAX_LOCALS
                || by_function.insert(entry.function, entry).is_some()
            {
                return Err("direct O0 function range/identity differs".into());
            }
            scratch_words[entry.function] = entry.scratch_words;
            at = entry.end;
        }
        if at != self.text.bytes.len() {
            return Err("direct O0 text not exactly partitioned into functions".into());
        }
        // Recreate ABI metadata only from the actual VerifiedProgram and
        // bounded candidate scratch counts, not a caller-supplied graph.
        let abi = match selected {
            Some(entry) => DirectAbiPlan::from_selected_proof(proof, &scratch_words, entry)?,
            None => DirectAbiPlan::from_proof(proof, &scratch_words)?,
        };
        let root = abi.entry().index();
        let order = std::iter::once(root).chain((0..count).filter(|&id| id != root));
        if !self.entries.iter().map(|e| e.function).eq(order)
            || !std::ptr::eq(abi.proof(), proof)
            || abi.function_count() != count
            || abi.max_depth() > MAX_DEPTH
            || abi.max_chain_bytes() > MAX_CHAIN_BYTES
        {
            return Err("direct O0 root/whole closure/depth/stack bound differs".into());
        }
        for entry in &self.entries {
            let id = abi
                .id_at(entry.function)
                .ok_or("direct O0 function ID absent")?;
            let f = abi.function(id).ok_or("direct O0 source function absent")?;
            let frame = abi.frame(id).ok_or("direct O0 function frame absent")?;
            if !std::ptr::eq(f, &proof.program().functions[entry.function])
                || frame.layout().frame_bytes() != entry.frame_bytes
                || frame.local_words() != f.locals.len()
                || frame.scratch_words() != entry.scratch_words
            {
                return Err("direct O0 exact source frame geometry differs".into());
            }
            // Exact prologue for this direct scalar ABI. This is a byte
            // witness check, not a substitute for independent full decode.
            let mut prologue = vec![0x55, 0x48, 0x89, 0xe5];
            if entry.frame_bytes != 0 {
                prologue.extend([0x48, 0x81, 0xec]);
                prologue.extend(entry.frame_bytes.to_le_bytes());
            }
            if !self.text.bytes[entry.start..entry.end].starts_with(&prologue) {
                return Err("direct O0 exact frame prologue differs".into());
            }
        }
        // The entire stored call graph is a DAG and belongs to the closed
        // main closure (DirectAbiPlan); an exact proof-dead site emits no CALL.
        let mut expected = BTreeMap::new();
        for site in abi.sites() {
            let caller = site.caller.index();
            if !proof.block_unreachable(&proof.program().functions[caller].name, site.block) {
                let key = (caller, site.block, site.statement, site.callee.index());
                if expected.insert(key, site).is_some() {
                    return Err("direct O0 duplicate source site identity".into());
                }
            }
        }
        if expected.len() != self.calls.len() {
            return Err("direct O0 missing/extra nondead emitted call site".into());
        }
        let mut offsets = BTreeSet::new();
        for call in &self.calls {
            let site = expected
                .remove(&(call.caller, call.block, call.statement, call.callee))
                .ok_or("direct O0 emitted site not a unique actual MIR call")?;
            let from = by_function
                .get(&call.caller)
                .ok_or("direct O0 caller range absent")?;
            let to = by_function
                .get(&call.callee)
                .ok_or("direct O0 callee range absent")?;
            let after = call
                .offset
                .checked_add(5)
                .ok_or("direct O0 E8 extent overflow")?;
            let store_end = after
                .checked_add(7)
                .ok_or("direct O0 result-store extent overflow")?;
            if call.offset < from.start
                || store_end > from.end
                || !offsets.insert(call.offset)
                || self.text.bytes[call.offset] != 0xe8
            {
                return Err("direct O0 actual call/site extent differs".into());
            }
            let delta = i32::from_le_bytes(
                self.text.bytes[call.offset + 1..after]
                    .try_into()
                    .map_err(|_| "direct O0 invalid rel32 extent")?,
            );
            if after.checked_add_signed(delta as isize) != Some(to.start) {
                return Err("direct O0 E8 not bound to retained callee entry".into());
            }
            // First instruction after return must commit RAX directly to
            // the source destination slot, not fabricated scratch storage.
            let mut want = vec![0x48, 0x89, 0x85];
            want.extend(site.result_slot.displacement().to_le_bytes());
            if self.text.bytes[after..store_end] != want {
                return Err("direct O0 exact caller result store differs".into());
            }
        }
        if !expected.is_empty()
            || offsets
                .iter()
                .zip(offsets.iter().skip(1))
                .any(|(&a, &b)| b - a < 12)
        {
            return Err("direct O0 incomplete or overlapping source call witnesses".into());
        }
        Ok(())
    }
}

/// The private direct candidate is only an immutable data artifact. Unlike
/// the first single-function route, this does not create even a finite matched
/// token yet: actual independent call/ABI trace validation is still required.
#[derive(Debug)]
pub(super) struct DirectArtifact {
    program: Program,
    selected: Option<String>,
    text: DirectText,
    bytes: Vec<u8>,
}
impl DirectArtifact {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn program(&self) -> &Program {
        &self.program
    }
    pub(super) fn entries(&self) -> &[FunctionEntry] {
        &self.text.entries
    }
    #[cfg(test)]
    pub(super) fn raw_text(&self) -> &[u8] {
        &self.text.text.bytes
    }
    pub(super) fn calls(&self) -> &[DirectCallSite] {
        &self.text.calls
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        self.check_binding_for(proof, None)
    }
    pub(super) fn check_binding_for(
        &self,
        proof: &VerifiedProgram,
        selected: Option<&str>,
    ) -> Result<(), String> {
        if self.selected.as_deref() != selected {
            return Err("direct O0 artifact belongs to another selected entry".into());
        }
        self.text.check_binding_for(proof, selected)?;
        if self.program != *proof.program() {
            return Err("direct O0 artifact belongs to another original MIR".into());
        }
        elf::validate(&self.bytes, &payload(&self.text.text)?, 0)
    }
}

pub(super) fn build_direct_candidate(proof: &VerifiedProgram) -> Result<DirectArtifact, String> {
    build_candidate_for(proof, None)
}
#[cfg(test)]
pub(super) fn build_direct_selected(
    proof: &VerifiedProgram,
    entry: &str,
) -> Result<DirectArtifact, String> {
    build_candidate_for(proof, Some(entry))
}
fn build_candidate_for(
    proof: &VerifiedProgram,
    selected: Option<&str>,
) -> Result<DirectArtifact, String> {
    DirectText::check_source(proof)?;
    let text = match selected {
        Some(entry) => super::call_lower::lower_direct_selected(proof, entry)?,
        None => super::call_lower::lower_direct(proof)?,
    };
    text.check_binding_for(proof, selected)?;
    let candidate = DirectArtifact {
        program: proof.program().clone(),
        selected: selected.map(str::to_owned),
        bytes: elf::encode(&payload(&text.text)?, 0)?,
        text,
    };
    candidate.check_binding_for(proof, selected)?;
    Ok(candidate)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proof(source: &str) -> VerifiedProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&parsed).unwrap();
        let report = rable_logic::verify(&mir);
        report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings))
    }

    const CALL: &str = "#[verified] #[total] fn identity(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn main()->u64 ensures{result==298}{return identity(298);}";
    const OTHER: &str = "#[verified] #[total] fn identity(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn main()->u64 ensures{result==42}{return identity(42);}";

    #[test]
    fn direct_candidate_exact_binding_and_model_return_without_abi_admission() {
        use rable_semantics::{Outcome, Value, compare_model_return, execute, model_linux_elf};
        let original = proof(CALL);
        let other = proof(OTHER);
        let candidate = build_direct_candidate(&original).unwrap();
        assert_eq!(candidate.program(), original.program());
        assert_eq!(candidate.entries().len(), 2);
        assert_eq!(candidate.calls().len(), 1);
        assert_eq!(candidate.entries()[0].start, 0);
        candidate.check_binding(&original).unwrap();
        assert!(candidate.check_binding(&other).is_err());
        let expected = execute(original.program(), "main", &[], 100_000);
        assert_eq!(expected, Outcome::Returned(Value::U64(298)));
        let observed = model_linux_elf(candidate.bytes(), 100_000).unwrap();
        compare_model_return(&expected, &observed).unwrap();
        assert_eq!((observed.exit_arg, observed.exit), (298, 42));
        assert_eq!(
            candidate.bytes(),
            build_direct_candidate(&original).unwrap().bytes()
        );
    }

    #[test]
    fn direct_witness_rejects_replaced_call_or_return_store_without_launch() {
        let original = proof(CALL);
        for change in 0..5 {
            let mut candidate = build_direct_candidate(&original).unwrap();
            let offset = candidate.calls()[0].offset;
            match change {
                0 => candidate.text.calls[0].offset += 1,
                1 => candidate.text.text.bytes[offset + 1] ^= 1,
                2 => candidate.text.text.bytes[offset + 8] ^= 1,
                3 => candidate.text.entries[0].frame_bytes += 16,
                _ => candidate.text.entries[1].start += 1,
            }
            assert!(candidate.check_binding(&original).is_err());
        }
    }
}
