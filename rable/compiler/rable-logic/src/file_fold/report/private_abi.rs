//! Evidence-only machine boundary for a file fold plus final report.
//! No caller/ELF, syscall, executable or host admission is created here.
use super::*;
use rable_mir::{BlockId, CheckId, Statement};
use std::collections::{BTreeMap, BTreeSet};

pub const WRITE_FAILURE_STATUS: u8 = 136;
const REPORT_WORDS: u32 = 3;
pub const MAX_REPORT_SLOT_BYTES: u32 = MAX_FOLD_EXPLICIT_SLOT_BYTES + 8 * REPORT_WORDS;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FileFoldReportScratch {
    pub fold: FileFoldScratch,
    /// Separate result slot: exact lo, hi and used words.
    pub report_offset: u32,
    pub report_bytes: u32,
    pub slot_bytes: u32,
}
#[derive(Debug)]
pub struct PrivateFileFoldReportAbi<'a> {
    proof: &'a VerifiedFileFoldReport,
    fold: PrivateFileFoldAbi<'a>,
    formatter: &'a Function,
    formatter_index: usize,
    original_formatter_index: usize,
    reachable: BTreeSet<&'a str>,
    scratch: FileFoldReportScratch,
}
impl<'a> PrivateFileFoldReportAbi<'a> {
    // Old fold codegen can reuse only this read-only checked ABI view, not
    // a verified public candidate or executable.
    pub fn fold(&self) -> &PrivateFileFoldAbi<'a> {
        &self.fold
    }
    pub fn formatter_program(&self) -> &'a Program {
        self.proof.source.projection()
    }
    pub fn formatter(&self) -> &'a Function {
        self.formatter
    }
    pub fn formatter_index(&self) -> usize {
        self.formatter_index
    }
    pub fn original_formatter_index(&self) -> usize {
        self.original_formatter_index
    }
    pub fn scratch(&self) -> FileFoldReportScratch {
        self.scratch
    }
    pub fn formatter_argument_words(&self) -> usize {
        1 + self.scratch.fold.state_words
    }
    pub fn formatter_result_words(&self) -> usize {
        REPORT_WORDS as usize
    }
    pub fn max_report_bytes(&self) -> usize {
        rable_semantics::bounded_report_write::CAPACITY
    }
    /// The initial machine profile is one-byte writes, so each successful
    /// return advances by exactly one. A terminal zero/error consumes no
    /// byte and cannot trigger another write. No bulk write ABI is inferred.
    pub fn max_write_calls(&self) -> usize {
        self.max_report_bytes()
    }
    pub fn write_failure_status(&self) -> u8 {
        WRITE_FAILURE_STATUS
    }
    pub fn reachable_formatter_function(&self, name: &str) -> bool {
        self.reachable.contains(name)
    }
    pub fn formatter_check_proved(&self, name: &str, id: CheckId) -> bool {
        self.reachable_formatter_function(name) && self.proof.ordinary.check_proved(name, id)
    }
    pub fn formatter_block_unreachable(&self, name: &str, id: BlockId) -> bool {
        self.reachable_formatter_function(name) && self.proof.ordinary.block_unreachable(name, id)
    }
}

impl VerifiedFileFoldReport {
    pub fn private_abi(&self) -> Result<PrivateFileFoldReportAbi<'_>, String> {
        let formatter = self.source.checked_entry()?;
        if self.ordinary.program() != self.source.projection()
            || self.fold.pure != *self.source.fold()
            || self.findings.iter().any(|f| f.verdict != Verdict::Proved)
        {
            return Err(
                "file fold report machine projection differs from exact verified source".into(),
            );
        }
        let fold = self.fold.private_abi()?;
        let source = self.source.projection();
        let names = source
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect::<BTreeMap<_, _>>();
        if names.len() != source.functions.len() {
            return Err("duplicate formatter function names".into());
        }
        let formatter_index = *names
            .get(formatter.name.as_str())
            .ok_or("missing formatter root")?;
        if source.functions.get(formatter_index) != Some(formatter) {
            return Err("formatter root differs".into());
        }
        let originals = formatter
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| match s {
                Statement::Call { function, .. } => Some(function.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [original] = originals.as_slice() else {
            return Err("formatter wrapper must call one actual source function".into());
        };
        let original_formatter_index = *names.get(original).ok_or("missing original formatter")?;
        if *original != "fold_report" || original_formatter_index == formatter_index {
            return Err("formatter source identity overlap".into());
        }
        let Ty::Record { fields, .. } = &formatter.ret else {
            return Err("invalid formatter record return".into());
        };
        let want = [("lo", Ty::U64), ("hi", Ty::U64), ("used", Ty::U64)];
        let layout = formatter
            .ret
            .record_layout()
            .ok_or("invalid formatter result layout")?;
        if fields.len() != 3
            || fields
                .iter()
                .zip(want)
                .any(|((name, t), (expected, ty))| name != expected || *t != ty)
            || layout.words != 3
            || layout.fields.len() != 3
            || layout
                .fields
                .iter()
                .enumerate()
                .any(|(i, f)| f.offset != i || f.words != 1)
        {
            return Err("formatter ABI must return exactly three flattened u64 words".into());
        }
        let mut reachable = BTreeSet::new();
        let mut pending = vec![formatter_index];
        while let Some(i) = pending.pop() {
            let f = source
                .functions
                .get(i)
                .ok_or("missing formatter closure function")?;
            if !reachable.insert(f.name.as_str()) {
                continue;
            }
            if !f.verified || !f.total {
                return Err("unproved formatter closure function".into());
            }
            for s in f.blocks.iter().flat_map(|b| &b.statements) {
                if let Statement::Call { function, .. } = s {
                    pending.push(
                        *names
                            .get(function.as_str())
                            .ok_or("unbound formatter callee")?,
                    );
                }
            }
        }
        if !reachable.contains(*original) || fold.reachable_function(original) {
            return Err("formatter root not exclusively reached through report wrapper".into());
        }
        let fold_scratch = fold.scratch();
        let report_offset = fold_scratch.slot_bytes;
        let report_bytes = 8 * REPORT_WORDS;
        let slot_bytes = report_offset
            .checked_add(report_bytes)
            .filter(|n| *n <= MAX_REPORT_SLOT_BYTES)
            .ok_or("file fold plus report slot overflow")?;
        if !report_offset.is_multiple_of(8) || rable_semantics::bounded_report_write::CAPACITY != 16
        {
            return Err("file fold report ABI geometry differs".into());
        }
        // The separate formatter closure retains its own proved ordinary
        // graph and local symbol namespace. No caller may coerce proof
        // evidence from a same-named callee in the older fold projection.
        Ok(PrivateFileFoldReportAbi {
            proof: self,
            fold,
            formatter,
            formatter_index,
            original_formatter_index,
            reachable,
            scratch: FileFoldReportScratch {
                fold: fold_scratch,
                report_offset,
                report_bytes,
                slot_bytes,
            },
        })
    }
}
