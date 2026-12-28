//! Independent model-only acceptance for the first closed O0 scalar route.
//! No assembler/lowering helpers are used here, and no generated image runs
//! on Linux. A successful comparison covers one deterministic initial state.
use super::Artifact;
use rable_logic::VerifiedProgram;
use rable_semantics::{ElfObservation, Outcome, compare_model_return, execute, model_linux_elf};

const HEADER: usize = 176;
const START_BYTES: usize = 17;
const LOAD_BASE: u64 = 0x400000;
const LIMIT: usize = 1024 * 1024;
const STEPS: u64 = 100_000;

fn fail(message: &str) -> String {
    message.to_owned()
}

// Independently assert the complete sectionless ELF envelope. Do not use
// the candidate's writer (or its constants) to construct the expectation.
fn envelope(bytes: &[u8], main_offset: usize) -> Result<(), String> {
    if !(HEADER + START_BYTES + 1..=LIMIT).contains(&bytes.len()) {
        return Err(fail("O0 ELF extent outside private model bound"));
    }
    let mut expected = [0; HEADER];
    let mut field = |at: usize, bits: &[u8]| {
        expected[at..at + bits.len()].copy_from_slice(bits);
    };
    field(0, b"\x7fELF\x02\x01\x01");
    field(16, &2u16.to_le_bytes());
    field(18, &62u16.to_le_bytes());
    field(20, &1u32.to_le_bytes());
    field(24, &(LOAD_BASE + HEADER as u64).to_le_bytes());
    field(32, &64u64.to_le_bytes());
    field(52, &64u16.to_le_bytes());
    field(54, &56u16.to_le_bytes());
    field(56, &2u16.to_le_bytes());
    field(64, &1u32.to_le_bytes());
    field(68, &5u32.to_le_bytes());
    field(80, &LOAD_BASE.to_le_bytes());
    field(88, &LOAD_BASE.to_le_bytes());
    field(96, &(bytes.len() as u64).to_le_bytes());
    field(104, &(bytes.len() as u64).to_le_bytes());
    field(112, &4096u64.to_le_bytes());
    field(120, &0x6474e551u32.to_le_bytes());
    field(124, &6u32.to_le_bytes());
    field(168, &16u64.to_le_bytes());
    if bytes[..HEADER] != expected {
        return Err(fail(
            "O0 ELF header/segment permissions or identity differs",
        ));
    }
    // Exact startup: direct CALL, transfer full RAX to RDI, exit(60), UD2.
    let start = &bytes[HEADER..HEADER + START_BYTES];
    if start[0] != 0xe8
        || start[5..] != [0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b]
    {
        return Err(fail("O0 startup instructions differ"));
    }
    let body = HEADER + START_BYTES;
    let target =
        i64::from(i32::from_le_bytes(start[1..5].try_into().unwrap())) + (HEADER + 5) as i64;
    let declared = body
        .checked_add(main_offset)
        .ok_or("O0 main offset overflow")?;
    if main_offset != 0 || declared >= bytes.len() || usize::try_from(target).ok() != Some(declared)
    {
        return Err(fail("O0 startup CALL is not bound to retained main entry"));
    }
    Ok(())
}

fn model_original(p: &VerifiedProgram) -> Result<Outcome, String> {
    let actual = execute(p.program(), "main", &[], STEPS);
    if !matches!(actual, Outcome::Returned(_)) {
        return Err(format!(
            "O0 source execution not a scalar return: {actual:?}"
        ));
    }
    Ok(actual)
}

fn compare_image(
    p: &VerifiedProgram,
    bytes: &[u8],
    entry: usize,
) -> Result<ElfObservation, String> {
    envelope(bytes, entry)?;
    let expected = model_original(p)?;
    let actual = model_linux_elf(bytes, STEPS)?;
    compare_model_return(&expected, &actual)?;
    if actual.exit != actual.exit_arg as u8 {
        return Err(fail(
            "O0 modeled low-byte status is not the full return projection",
        ));
    }
    Ok(actual)
}

/// Bind acceptance to the checked original program, not any source text
/// parsed again from an external path or expected status supplied by the
/// candidate emitter. Validation is not a public admission token.
#[cfg(test)]
pub(super) fn validate(p: &VerifiedProgram, candidate: &Artifact) -> Result<(), String> {
    observe(p, candidate).map(|_| ())
}

/// The private shared backend interface can retain the complete observation
/// without re-decoding or weakening the existing exact scalar validation.
pub(super) fn observe(p: &VerifiedProgram, candidate: &Artifact) -> Result<ElfObservation, String> {
    candidate.check_binding(p)?;
    if candidate.program() != p.program() {
        return Err(fail("O0 artifact carries different original verified MIR"));
    }
    compare_image(p, candidate.bytes(), candidate.text_entry_offset())
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use crate::emit_elf;
    use rable_semantics::Value;
    use std::{fs, os::unix::fs::PermissionsExt};

    fn proof(source: &str) -> VerifiedProgram {
        let parsed = rable_syntax::parse(source).expect("fixed source syntax");
        let mir = rable_mir::lower(&parsed).expect("fixed source MIR");
        let report = rable_logic::verify(&mir);
        report
            .verified
            .unwrap_or_else(|| panic!("fixed source proof: {:?}", report.findings))
    }

    // Fixed benign inputs only. The existing Cranelift route emits a
    // separate file under a private temporary directory, read immediately
    // as immutable data for the independent decoder, never executed.
    fn baseline(program: &VerifiedProgram) -> ElfObservation {
        let dir = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .unwrap();
        let path = dir.path().join("baseline-model-only");
        emit_elf(program, &path).expect("existing baseline emitter");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
        let bytes = fs::read(&path).unwrap();
        let observation = model_linux_elf(&bytes, STEPS).expect("existing baseline actual decode");
        compare_model_return(&model_original(program).unwrap(), &observation).unwrap();
        assert_eq!(fs::read(path).unwrap(), bytes);
        observation
    }

    const LITERAL: &str = "#[verified] #[total] fn main()->u64 ensures {result==42} {return 42;}";
    const SAME_LOW_BYTE: &str =
        "#[verified] #[total] fn main()->u64 ensures {result==298} {return 298;}";

    #[test]
    fn fixed_scalar_o0_returns_match_original_mir_and_old_backend() {
        let cases = [
            (LITERAL, Value::U64(42)),
            (SAME_LOW_BYTE, Value::U64(298)),
            (
                "#[verified] #[total] fn main()->u64 ensures{result==18446744073709551615}{return 18446744073709551615;}",
                Value::U64(u64::MAX),
            ),
            (
                "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut n:u64=6;n=n*7;n=n+4;n=n-4;return n;}",
                Value::U64(42),
            ),
            (
                "#[verified] #[total] fn main()->u64 ensures{result==42}{let a:u64=0x2a;let b:u64=0x0f;return ((a ^ b) & 0x30) | 0x0a;}",
                Value::U64(42),
            ),
            (
                "#[verified] #[total] fn main()->u64 ensures{result==42}{let a:u64=18446744073709551615;let b:u64=42;if a>b{return b;}return 0;}",
                Value::U64(42),
            ),
            (
                "#[verified] #[total] fn main()->bool ensures{result}{let a:u64=42;let b:u64=43;return !(a==b);}",
                Value::Bool(true),
            ),
            (
                "#[verified] #[total] fn main()->bool ensures{!result}{return false;}",
                Value::Bool(false),
            ),
        ];
        let mut images_with_42 = std::collections::BTreeSet::new();
        let mut first = None;
        let mut second = None;
        for (src, want) in cases {
            let p = proof(src);
            let expected = Outcome::Returned(want);
            assert_eq!(model_original(&p).unwrap(), expected);
            let candidate = super::super::build_candidate(&p).expect("closed O0 fixture");
            validate(&p, &candidate).unwrap();
            let before = candidate.bytes().to_vec();
            let actual = compare_image(&p, &before, candidate.text_entry_offset()).unwrap();
            let old = baseline(&p);
            assert_eq!((actual.exit_arg, actual.exit), (old.exit_arg, old.exit));
            assert_eq!(candidate.bytes(), before);
            if actual.exit_arg == 42 {
                // No compile-time evaluation masquerading as our O0 backend:
                // the four different source bodies with equal output must
                // produce distinct generated images.
                assert!(images_with_42.insert(before.clone()));
            }
            if src == LITERAL {
                first = Some(before);
            } else if src == SAME_LOW_BYTE {
                second = Some(before);
            }
        }
        assert_eq!(images_with_42.len(), 4);
        assert_ne!(first, second);
    }

    #[test]
    fn reject_wrong_original_even_if_low_byte_and_shape_match() {
        let p = proof(LITERAL);
        let alternate = proof(SAME_LOW_BYTE);
        let good = super::super::build_candidate(&p).unwrap();
        let wrong = super::super::build_candidate(&alternate).unwrap();
        validate(&p, &good).unwrap();
        validate(&alternate, &wrong).unwrap();
        assert!(validate(&p, &wrong).is_err());
        // Bypass artifact identity only inside this negative test: a different
        // otherwise-valid machine image still fails full-word comparison.
        envelope(wrong.bytes(), wrong.text_entry_offset()).unwrap();
        assert!(compare_image(&p, wrong.bytes(), wrong.text_entry_offset()).is_err());
        assert!(compare_image(&alternate, good.bytes(), good.text_entry_offset()).is_err());
        // Independent mutation of one decoded MOV-immediate field in the
        // retained literal fixture. Change the high byte only: 42 -> 298.
        // The envelope and low-byte exit stay unchanged, but full MIR must
        // reject. No emitter helper, relocation table or oracle bytes are used.
        let mut mutated = good.bytes().to_vec();
        let literal_positions = mutated[HEADER + START_BYTES..]
            .windows(10)
            .enumerate()
            .filter_map(|(i, w)| {
                (matches!(w[0], 0x48 | 0x49)
                    && (0xb8..=0xbf).contains(&w[1])
                    && w[2..] == 42u64.to_le_bytes())
                .then_some(HEADER + START_BYTES + i + 2)
            })
            .collect::<Vec<_>>();
        assert_eq!(literal_positions.len(), 1, "fixed literal immediate");
        mutated[literal_positions[0] + 1] = 1;
        envelope(&mutated, good.text_entry_offset()).unwrap();
        let observed = model_linux_elf(&mutated, STEPS).expect("mutated code is still decodable");
        assert_eq!((observed.exit_arg, observed.exit), (298, 42));
        assert!(compare_image(&p, &mutated, good.text_entry_offset()).is_err());
        // Separate structural failures: malformed envelope, changed startup,
        // incorrect entry metadata, and truncated text never get acceptance.
        for (offset, xor) in [
            (0usize, 1u8),
            (24, 1),
            (68, 2),
            (124, 1),
            (HEADER + 1, 1),
            (HEADER + 5, 1),
        ] {
            let mut clone = good.bytes().to_vec();
            clone[offset] ^= xor;
            assert!(
                compare_image(&p, &clone, good.text_entry_offset()).is_err(),
                "mutation {offset}"
            );
        }
        assert!(compare_image(&p, good.bytes(), usize::MAX).is_err());
        assert!(
            compare_image(
                &p,
                &good.bytes()[..good.bytes().len() - 1],
                good.text_entry_offset()
            )
            .is_err()
        );
        validate(&p, &good).unwrap();
    }
}
