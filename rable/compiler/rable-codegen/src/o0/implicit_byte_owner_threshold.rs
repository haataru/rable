//! Independent fixed threshold-model acceptance catalog. The existing model
//! controls largest permitted mmap, not arbitrary independent allocation
//! responses. This catalog is not full allocation/ownership coverage, and
//! its source-only tests do not run any generated ELF.
#[cfg(test)]
use rable_logic::VerifiedByteBuffer;
use rable_logic::{
    ProofNormalObservation as Obs, ProofReadOutcome as In, ProofValue as Ret,
    ProofWriteObservation as Out,
};
#[cfg(test)]
use rable_mir::ownership::byte_buffer as ir;
use rable_semantics::{ElfObservation, ElfStdioObservation, Stdin, StdioPolicy, Stdout};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit threshold comparator: {s}")
}
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Case {
    Closed,
    FourOwners,
    Append,
    RoundTrip,
    EmptyUtf8,
    OwningResult,
    IoWithEmptyOwner,
}
#[cfg(test)]
impl Case {
    pub(super) const ALL: [Self; 7] = [
        Self::Closed,
        Self::FourOwners,
        Self::Append,
        Self::RoundTrip,
        Self::EmptyUtf8,
        Self::OwningResult,
        Self::IoWithEmptyOwner,
    ];
    pub(super) fn source(self) -> String {
        match self {
            Self::Closed => {
                include_str!("../../../rable-mir/tests/fixtures/byte-buffer/closed-main.rb").into()
            }
            Self::FourOwners => {
                include_str!("../../../rable-mir/tests/fixtures/byte-buffer/four-owners.rb").into()
            }
            Self::Append => {
                include_str!("../../../rable-mir/tests/fixtures/byte-buffer/string-append.rb")
                    .into()
            }
            Self::RoundTrip => {
                include_str!("../../../rable-mir/tests/fixtures/byte-buffer/string-roundtrip.rb")
                    .into()
            }
            Self::EmptyUtf8 => {
                include_str!("../../../rable-mir/tests/fixtures/byte-buffer/utf8-valid.rb").into()
            }
            Self::OwningResult => {
                include_str!("../../../rable-mir/tests/fixtures/byte-buffer/owning-result.rb")
                    .into()
            }
            // Existing stdio source with the existing empty-owner composition
            // from the original stdio source test, not a pure scalar callback.
            Self::IoWithEmptyOwner => {
                include_str!("../../../rable-mir/tests/fixtures/stdio/echo-byte.rb")
                    .replace("effects [Io]", "effects [Io, Alloc]")
                    .replace(
                        "let mut byte:",
                        "let mut v: Vec<u8> = vec_empty::<u8>(); vec_drop(v); let mut byte:",
                    )
            }
        }
    }
    pub(super) fn proof(self) -> R<VerifiedByteBuffer> {
        let src = self.source();
        let (f, a) = ir::lower_source_multi(
            &rable_syntax::parse(&src).map_err(|why| format!("fixed parse: {why:?}"))?,
        )
        .map_err(|why| format!("fixed lower: {why:?}"))?;
        rable_logic::verify_byte_buffer_multi(&f, &a).map_err(|why| format!("fixed proof: {why:?}"))
    }
    fn expectation(self, threshold: u64) -> R<Ret> {
        if threshold > 1024 * 1024 {
            return Err(err("threshold exceeds existing model"));
        }
        Ok(match self {
            Self::Closed => Ret::U8(if threshold >= 16 { 42 } else { 0 }),
            Self::FourOwners => Ret::U8(if threshold >= 1 { 11 } else { 0 }),
            Self::Append => Ret::U8(if threshold >= 2 { 66 } else { 0 }),
            Self::RoundTrip => Ret::U8(if threshold >= 2 { 65 } else { 0 }),
            Self::EmptyUtf8 => Ret::Bool(true),
            Self::OwningResult => Ret::U8(if threshold >= 1 { 1 } else { 0 }),
            Self::IoWithEmptyOwner => return Err(err("stdio requires exact separate policy")),
        })
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Policy {
    AllocatorThreshold(u64),
    Stdio(StdioPolicy),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Row {
    pub(super) policy: Policy,
    pub(super) expected: Obs,
}
fn word(v: Ret) -> u64 {
    match v {
        Ret::Unit => 0,
        Ret::U8(n) => n.into(),
        Ret::U64(n) => n,
        Ret::Bool(n) => n.into(),
    }
}
impl Row {
    fn compare_return(&self, elf: &ElfObservation) -> R<()> {
        let expected = word(self.expected.return_value);
        if elf.exit_arg != expected || elf.exit != expected as u8 {
            return Err(err("full source result differs"));
        }
        Ok(())
    }
    pub(super) fn compare_allocator(&self, elf: &ElfObservation) -> R<()> {
        if !matches!(self.policy, Policy::AllocatorThreshold(_))
            || self.expected.read.is_some()
            || self.expected.write.is_some()
        {
            return Err(err("allocator policy cannot substitute stdio"));
        }
        self.compare_return(elf)
    }
    pub(super) fn compare_stdio(&self, actual: &ElfStdioObservation) -> R<()> {
        if !matches!(self.policy, Policy::Stdio(_)) {
            return Err(err("stdio policy cannot substitute allocator"));
        }
        self.compare_return(&actual.elf)?;
        let input = actual.stdin.map(|s| match s {
            Stdin::Byte(b) => In::Byte(b),
            Stdin::Eof => In::Eof,
            Stdin::Error => In::Error,
        });
        let output = actual.stdout.map(|w| Out {
            byte: w.byte,
            success: w.outcome == Stdout::Success,
        });
        if input != self.expected.read
            || output != self.expected.write
            || actual.stdout_byte() != self.expected.stdout_byte()
        {
            return Err(err("exact stdio byte/status or presence differs"));
        }
        Ok(())
    }
}
#[cfg(test)]
pub(super) struct Catalog<'p> {
    case: Case,
    proof: &'p VerifiedByteBuffer,
    rows: Vec<Row>,
}
#[cfg(test)]
impl<'p> Catalog<'p> {
    pub(super) fn prepare(case: Case, proof: &'p VerifiedByteBuffer) -> R<Self> {
        let original = case.proof()?;
        if original.function() != proof.function()
            || original.allowed_returns() != proof.allowed_returns()
            || original.observed_normal_observations() != proof.observed_normal_observations()
        {
            return Err(err("fixed original source proof differs"));
        }
        let reference =
            rable_semantics::byte_buffer_cfg::explore_closed_multi(proof.function(), 65_536)
                .map_err(|why| format!("fixed independent reference: {why:?}"))?;
        proof
            .check_reference_observations(&reference)
            .map_err(|why| format!("fixed reference mismatch: {why:?}"))?;
        let mut rows = vec![];
        if case == Case::IoWithEmptyOwner {
            for input in (0u16..=255)
                .map(|n| Stdin::Byte(n as u8))
                .chain([Stdin::Eof, Stdin::Error])
            {
                for stdout in [Stdout::Success, Stdout::Error] {
                    let (read, write, ret) = match input {
                        Stdin::Byte(byte) => (
                            In::Byte(byte),
                            Some(Out {
                                byte,
                                success: stdout == Stdout::Success,
                            }),
                            if stdout == Stdout::Success { 0 } else { 2 },
                        ),
                        Stdin::Eof => (In::Eof, None, 1),
                        Stdin::Error => (In::Error, None, 2),
                    };
                    rows.push(Row {
                        policy: Policy::Stdio(StdioPolicy {
                            stdin: input,
                            stdout,
                            allow_mmap_at_most: Some(0),
                        }),
                        expected: Obs {
                            return_value: Ret::U8(ret),
                            read: Some(read),
                            write,
                        },
                    });
                }
            }
        } else {
            for threshold in [0, 1, 2, 16, 1024 * 1024] {
                rows.push(Row {
                    policy: Policy::AllocatorThreshold(threshold),
                    expected: Obs {
                        return_value: case.expectation(threshold)?,
                        read: None,
                        write: None,
                    },
                });
            }
        }
        if rows
            .iter()
            .any(|r| !proof.observed_normal_observations().contains(&r.expected))
        {
            return Err(err(
                "literal threshold result not in original proved relation",
            ));
        }
        Ok(Self { case, proof, rows })
    }
    pub(super) fn rows(&self, proof: &VerifiedByteBuffer) -> R<&[Row]> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(err("detached original proof"));
        }
        if Self::prepare(self.case, self.proof)?.rows != self.rows {
            return Err(err("threshold catalog changed"));
        }
        Ok(&self.rows)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fixed_threshold_literal_source_catalog_only_no_machine_claim() {
        let mut count = 0;
        for c in Case::ALL {
            let proof = c.proof().unwrap();
            let cat = Catalog::prepare(c, &proof).unwrap();
            let rows = cat.rows(&proof).unwrap();
            assert_eq!(
                rows.len(),
                if c == Case::IoWithEmptyOwner { 516 } else { 5 }
            );
            assert!(cat.rows(&proof.clone()).is_err());
            count += rows.len();
        }
        assert_eq!(count, 546);
    }
    #[test]
    fn comparator_rejects_mismatched_policy_and_full_value_using_synthetic_negative() {
        let row = Row {
            policy: Policy::AllocatorThreshold(1),
            expected: Obs {
                return_value: Ret::U8(42),
                read: None,
                write: None,
            },
        };
        let wrong = ElfObservation {
            exit: 42,
            exit_arg: 298,
            instructions: 1,
        };
        assert!(row.compare_allocator(&wrong).is_err());
        assert!(
            row.compare_stdio(&ElfStdioObservation {
                elf: wrong,
                stdin: None,
                stdout: None
            })
            .is_err()
        );
    }
}
