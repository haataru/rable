//! Bounded canonical portable proof envelope framing. This module does not
//! evaluate a query, verify a certificate or create an admission witness.
use rable_logic::linear::{BranchCertificate, Certificate};
use rable_logic::portable::{
    MAX_PORTABLE_BYTES, MAX_PORTABLE_MULTIPLIERS, MAX_PORTABLE_QUERIES, PortableProof,
    PortableQuery, QueryEvidence,
};
use std::fmt;
use std::fs;
use std::io::{Read, Write};
use std::path::Path;

const MAGIC: &[u8; 8] = b"RABLEPRF";
pub const PORTABLE_VERSION: u16 = 1;
const MAX_PROGRAM_BYTES: usize = 16 * 1024 * 1024;
const MAX_QUERY_BYTES: usize = 2 * 1024 * 1024;
const MAX_LABEL_BYTES: usize = 64 * 1024;
const MAX_WITNESS_VALUE_BYTES: usize = 128;
// The strict linear fragment's current per-query structural limits.
const MAX_BRANCHES: usize = 256;
const MAX_ROWS: usize = 1024;
const MAX_VARIABLES: usize = 512;
const MAX_TOTAL_WITNESSES: usize = 1_000_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EnvelopeErrorKind {
    InvalidHeader,
    UnsupportedVersion(u16),
    UnexpectedEof,
    InvalidEvidenceTag(u8),
    InvalidUtf8,
    LimitExceeded(&'static str),
    IntegerOverflow,
    Noncanonical(&'static str),
    TrailingBytes,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnvelopeError {
    pub offset: usize,
    pub kind: EnvelopeErrorKind,
}

impl fmt::Display for EnvelopeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "portable proof byte {}: ", self.offset)?;
        match &self.kind {
            EnvelopeErrorKind::InvalidHeader => write!(f, "invalid header"),
            EnvelopeErrorKind::UnsupportedVersion(version) => {
                write!(f, "unsupported version {version}")
            }
            EnvelopeErrorKind::UnexpectedEof => write!(f, "unexpected end of input"),
            EnvelopeErrorKind::InvalidEvidenceTag(tag) => write!(f, "invalid evidence tag {tag}"),
            EnvelopeErrorKind::InvalidUtf8 => write!(f, "invalid UTF-8"),
            EnvelopeErrorKind::LimitExceeded(limit) => write!(f, "{limit} limit exceeded"),
            EnvelopeErrorKind::IntegerOverflow => write!(f, "integer does not fit representation"),
            EnvelopeErrorKind::Noncanonical(field) => write!(f, "noncanonical {field}"),
            EnvelopeErrorKind::TrailingBytes => write!(f, "trailing bytes"),
        }
    }
}
impl std::error::Error for EnvelopeError {}

type Result<T> = std::result::Result<T, EnvelopeError>;

fn error(offset: usize, kind: EnvelopeErrorKind) -> EnvelopeError {
    EnvelopeError { offset, kind }
}

#[derive(Default)]
struct Budget {
    multipliers: usize,
    witnesses: usize,
}

impl Budget {
    fn add(
        used: &mut usize,
        amount: usize,
        max: usize,
        offset: usize,
        label: &'static str,
    ) -> Result<()> {
        let next = used
            .checked_add(amount)
            .filter(|&value| value <= max)
            .ok_or_else(|| error(offset, EnvelopeErrorKind::LimitExceeded(label)))?;
        *used = next;
        Ok(())
    }

    fn multipliers(&mut self, amount: usize, offset: usize) -> Result<()> {
        Self::add(
            &mut self.multipliers,
            amount,
            MAX_PORTABLE_MULTIPLIERS,
            offset,
            "aggregate multipliers",
        )
    }

    fn witnesses(&mut self, amount: usize, offset: usize) -> Result<()> {
        Self::add(
            &mut self.witnesses,
            amount,
            MAX_TOTAL_WITNESSES,
            offset,
            "aggregate witness bindings",
        )
    }
}

fn witness_value(value: &str) -> bool {
    matches!(value, "true" | "false")
        || value
            .parse::<i128>()
            .is_ok_and(|number| number.to_string() == value)
}

#[derive(Default)]
struct Writer {
    bytes: Vec<u8>,
    budget: Budget,
}

impl Writer {
    fn offset(&self) -> usize {
        self.bytes.len()
    }

    fn put(&mut self, bytes: &[u8]) -> Result<()> {
        self.offset()
            .checked_add(bytes.len())
            .filter(|&len| len <= MAX_PORTABLE_BYTES)
            .ok_or_else(|| error(self.offset(), EnvelopeErrorKind::LimitExceeded("byte")))?;
        self.bytes.try_reserve(bytes.len()).map_err(|_| {
            error(
                self.offset(),
                EnvelopeErrorKind::LimitExceeded("allocation"),
            )
        })?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    fn integer(&mut self, value: usize) -> Result<()> {
        let value = u64::try_from(value)
            .map_err(|_| error(self.offset(), EnvelopeErrorKind::IntegerOverflow))?;
        self.put(&value.to_le_bytes())
    }

    fn count(&mut self, count: usize, max: usize, label: &'static str) -> Result<()> {
        if count > max {
            return Err(error(
                self.offset(),
                EnvelopeErrorKind::LimitExceeded(label),
            ));
        }
        self.integer(count)
    }

    fn blob(&mut self, bytes: &[u8], max: usize, label: &'static str) -> Result<()> {
        if bytes.is_empty() {
            return Err(error(self.offset(), EnvelopeErrorKind::Noncanonical(label)));
        }
        self.count(bytes.len(), max, label)?;
        self.put(bytes)
    }

    fn string(&mut self, value: &str, max: usize, label: &'static str) -> Result<()> {
        self.blob(value.as_bytes(), max, label)
    }

    fn certificate(&mut self, certificate: &Certificate) -> Result<()> {
        self.count(certificate.branches.len(), MAX_BRANCHES, "branch count")?;
        for branch in &certificate.branches {
            let count = branch.multipliers.len();
            if count == 0 {
                return Err(error(
                    self.offset(),
                    EnvelopeErrorKind::Noncanonical("empty branch multipliers"),
                ));
            }
            let at = self.offset();
            self.budget.multipliers(count, at)?;
            self.count(count, MAX_ROWS, "branch multiplier count")?;
            let mut previous = None;
            for &(row, weight) in &branch.multipliers {
                if row >= MAX_ROWS || weight <= 0 || previous.is_some_and(|prev| prev >= row) {
                    return Err(error(
                        self.offset(),
                        EnvelopeErrorKind::Noncanonical("row multiplier"),
                    ));
                }
                self.integer(row)?;
                self.put(&weight.to_le_bytes())?;
                previous = Some(row);
            }
        }
        Ok(())
    }

    fn model(&mut self, model: &[(String, String)]) -> Result<()> {
        let at = self.offset();
        self.budget.witnesses(model.len(), at)?;
        self.count(model.len(), MAX_VARIABLES, "witness count")?;
        let mut previous: Option<&str> = None;
        for (name, value) in model {
            if previous.is_some_and(|prev| prev >= name.as_str()) {
                return Err(error(
                    self.offset(),
                    EnvelopeErrorKind::Noncanonical("witness name order"),
                ));
            }
            if !witness_value(value) {
                return Err(error(
                    self.offset(),
                    EnvelopeErrorKind::Noncanonical("witness value"),
                ));
            }
            self.string(name, MAX_LABEL_BYTES, "witness name")?;
            self.string(value, MAX_WITNESS_VALUE_BYTES, "witness value")?;
            previous = Some(name.as_str());
        }
        Ok(())
    }
}

/// Encode only the exact canonical ordered evidence. Never normalize, sort,
/// or silently alter an imported witness before writing it.
pub fn encode(proof: &PortableProof) -> Result<Vec<u8>> {
    let mut writer = Writer::default();
    writer.put(MAGIC)?;
    writer.put(&PORTABLE_VERSION.to_le_bytes())?;
    writer.blob(&proof.program, MAX_PROGRAM_BYTES, "MIR program bytes")?;
    writer.count(proof.queries.len(), MAX_PORTABLE_QUERIES, "query count")?;
    for (expected, query) in proof.queries.iter().enumerate() {
        if query.id != expected {
            return Err(error(
                writer.offset(),
                EnvelopeErrorKind::Noncanonical("query ID"),
            ));
        }
        writer.integer(query.id)?;
        writer.string(&query.function, MAX_LABEL_BYTES, "function name")?;
        writer.string(&query.obligation, MAX_LABEL_BYTES, "obligation label")?;
        writer.string(&query.query, MAX_QUERY_BYTES, "query bytes")?;
        match &query.evidence {
            QueryEvidence::Unsat(certificate) => {
                writer.put(&[0])?;
                writer.certificate(certificate)?;
            }
            QueryEvidence::Sat(model) => {
                writer.put(&[1])?;
                writer.model(model)?;
            }
        }
    }
    Ok(writer.bytes)
}

struct Reader<'a> {
    bytes: &'a [u8],
    offset: usize,
    budget: Budget,
}
impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Result<Self> {
        if bytes.len() > MAX_PORTABLE_BYTES {
            return Err(error(0, EnvelopeErrorKind::LimitExceeded("byte")));
        }
        Ok(Self {
            bytes,
            offset: 0,
            budget: Budget::default(),
        })
    }

    fn take(&mut self, count: usize) -> Result<&'a [u8]> {
        let start = self.offset;
        let end = start
            .checked_add(count)
            .ok_or_else(|| error(start, EnvelopeErrorKind::IntegerOverflow))?;
        let data = self
            .bytes
            .get(start..end)
            .ok_or_else(|| error(start, EnvelopeErrorKind::UnexpectedEof))?;
        self.offset = end;
        Ok(data)
    }

    fn fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        let mut bytes = [0; N];
        bytes.copy_from_slice(self.take(N)?);
        Ok(bytes)
    }

    fn integer(&mut self) -> Result<usize> {
        let at = self.offset;
        usize::try_from(u64::from_le_bytes(self.fixed()?))
            .map_err(|_| error(at, EnvelopeErrorKind::IntegerOverflow))
    }

    fn count(&mut self, max: usize, min_bytes: usize, label: &'static str) -> Result<usize> {
        let at = self.offset;
        let count = self.integer()?;
        if count > max {
            return Err(error(at, EnvelopeErrorKind::LimitExceeded(label)));
        }
        // Check a conservative minimum encoded length before allocating a
        // collection, even when the count otherwise fits its own limit.
        let remaining = self.bytes.len() - self.offset;
        if count
            .checked_mul(min_bytes)
            .is_none_or(|len| len > remaining)
        {
            return Err(error(at, EnvelopeErrorKind::UnexpectedEof));
        }
        Ok(count)
    }

    fn blob(&mut self, max: usize, label: &'static str) -> Result<&'a [u8]> {
        let at = self.offset;
        let len = self.count(max, 1, label)?;
        if len == 0 {
            return Err(error(at, EnvelopeErrorKind::Noncanonical(label)));
        }
        self.take(len)
    }

    fn string(&mut self, max: usize, label: &'static str) -> Result<String> {
        let data = self.blob(max, label)?;
        let start = self.offset - data.len();
        std::str::from_utf8(data)
            .map(str::to_owned)
            .map_err(|e| error(start + e.valid_up_to(), EnvelopeErrorKind::InvalidUtf8))
    }

    fn certificate(&mut self) -> Result<Certificate> {
        // Every nonempty branch has an encoded row count and at least one
        // row/weight pair. An empty certificate (zero branches) is allowed.
        let len = self.count(MAX_BRANCHES, 32, "branch count")?;
        let mut branches = Vec::with_capacity(len);
        for _ in 0..len {
            let at = self.offset;
            let count = self.count(MAX_ROWS, 24, "branch multiplier count")?;
            if count == 0 {
                return Err(error(
                    at,
                    EnvelopeErrorKind::Noncanonical("empty branch multipliers"),
                ));
            }
            self.budget.multipliers(count, at)?;
            let mut multipliers = Vec::with_capacity(count);
            let mut previous = None;
            for _ in 0..count {
                let at = self.offset;
                let row = self.integer()?;
                let weight = i128::from_le_bytes(self.fixed()?);
                if row >= MAX_ROWS || weight <= 0 || previous.is_some_and(|prev| prev >= row) {
                    return Err(error(at, EnvelopeErrorKind::Noncanonical("row multiplier")));
                }
                multipliers.push((row, weight));
                previous = Some(row);
            }
            branches.push(BranchCertificate { multipliers });
        }
        Ok(Certificate { branches })
    }

    fn model(&mut self) -> Result<Vec<(String, String)>> {
        // Each nonempty name/value has a length word and at least one byte.
        let at = self.offset;
        let len = self.count(MAX_VARIABLES, 18, "witness count")?;
        self.budget.witnesses(len, at)?;
        let mut model = Vec::<(String, String)>::with_capacity(len);
        for _ in 0..len {
            let at = self.offset;
            let name = self.string(MAX_LABEL_BYTES, "witness name")?;
            if model.last().is_some_and(|(prev, _)| prev >= &name) {
                return Err(error(
                    at,
                    EnvelopeErrorKind::Noncanonical("witness name order"),
                ));
            }
            let at = self.offset;
            let value = self.string(MAX_WITNESS_VALUE_BYTES, "witness value")?;
            if !witness_value(&value) {
                return Err(error(at, EnvelopeErrorKind::Noncanonical("witness value")));
            }
            model.push((name, value));
        }
        Ok(model)
    }
}

/// Decode bounded, structurally canonical evidence. A successful decode
/// does not validate any actual solver obligation or prove the program.
pub fn decode(bytes: &[u8]) -> Result<PortableProof> {
    let mut reader = Reader::new(bytes)?;
    if &reader.fixed::<8>()? != MAGIC {
        return Err(error(0, EnvelopeErrorKind::InvalidHeader));
    }
    let version = u16::from_le_bytes(reader.fixed()?);
    if version != PORTABLE_VERSION {
        return Err(error(8, EnvelopeErrorKind::UnsupportedVersion(version)));
    }
    let program = reader
        .blob(MAX_PROGRAM_BYTES, "MIR program bytes")?
        .to_vec();
    // ID, three nonempty length-prefixed strings, tag, evidence vector count.
    let len = reader.count(MAX_PORTABLE_QUERIES, 44, "query count")?;
    let mut queries = Vec::with_capacity(len);
    for expected in 0..len {
        let at = reader.offset;
        let id = reader.integer()?;
        if id != expected {
            return Err(error(at, EnvelopeErrorKind::Noncanonical("query ID")));
        }
        let function = reader.string(MAX_LABEL_BYTES, "function name")?;
        let obligation = reader.string(MAX_LABEL_BYTES, "obligation label")?;
        let query = reader.string(MAX_QUERY_BYTES, "query bytes")?;
        let at = reader.offset;
        let evidence = match reader.fixed::<1>()?[0] {
            0 => QueryEvidence::Unsat(reader.certificate()?),
            1 => QueryEvidence::Sat(reader.model()?),
            tag => return Err(error(at, EnvelopeErrorKind::InvalidEvidenceTag(tag))),
        };
        queries.push(PortableQuery {
            id,
            function,
            obligation,
            query,
            evidence,
        });
    }
    if reader.offset != bytes.len() {
        return Err(error(reader.offset, EnvelopeErrorKind::TrailingBytes));
    }
    Ok(PortableProof { program, queries })
}

/// Read a local regular file within the total envelope byte cap. The
/// metadata check is only an optimization; the physical read is also bounded.
pub fn read_file(path: &Path) -> std::result::Result<PortableProof, String> {
    let metadata = fs::metadata(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    let over_limit = || {
        format!(
            "{} exceeds the {MAX_PORTABLE_BYTES}-byte portable proof limit",
            path.display()
        )
    };
    if metadata.len() > MAX_PORTABLE_BYTES as u64 {
        return Err(over_limit());
    }
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|file| {
            file.take((MAX_PORTABLE_BYTES + 1) as u64)
                .read_to_end(&mut bytes)
        })
        .map_err(|e| format!("reading {}: {e}", path.display()))?;
    if bytes.len() > MAX_PORTABLE_BYTES {
        return Err(over_limit());
    }
    decode(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

/// Publish an encoded envelope without clobbering. This is a complete
/// same-directory temporary-file publication, not a crash-durability claim.
pub fn write_file(path: &Path, proof: &PortableProof) -> std::result::Result<(), String> {
    let bytes = encode(proof).map_err(|e| e.to_string())?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut temporary = tempfile::NamedTempFile::new_in(parent)
        .map_err(|e| format!("creating proof artifact: {e}"))?;
    temporary
        .write_all(&bytes)
        .map_err(|e| format!("writing proof artifact: {e}"))?;
    temporary
        .persist_noclobber(path)
        .map_err(|e| format!("cannot publish {}: {}", path.display(), e.error))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mixed() -> PortableProof {
        PortableProof {
            // Envelope framing deliberately does not pretend to verify these
            // placeholder inner bytes or the query evidence.
            program: b"exact typed MIR fixture bytes".to_vec(),
            queries: vec![
                PortableQuery {
                    id: 0,
                    function: "function".into(),
                    obligation: "prove: impossible".into(),
                    query: "(assert false)\n(check-sat)\n".into(),
                    evidence: QueryEvidence::Unsat(Certificate {
                        branches: vec![
                            BranchCertificate {
                                multipliers: vec![(0, 1), (3, i128::MAX)],
                            },
                            BranchCertificate {
                                multipliers: vec![(9, 5)],
                            },
                        ],
                    }),
                },
                PortableQuery {
                    id: 1,
                    function: "функция".into(),
                    obligation: "feasible: entry".into(),
                    query: "(declare-const a Int)\n(check-sat)\n".into(),
                    evidence: QueryEvidence::Sat(vec![
                        ("a".into(), i128::MIN.to_string()),
                        ("b".into(), "true".into()),
                        ("c".into(), "0".into()),
                    ]),
                },
            ],
        }
    }

    fn single(evidence: QueryEvidence) -> PortableProof {
        PortableProof {
            program: vec![42],
            queries: vec![PortableQuery {
                id: 0,
                function: "f".into(),
                obligation: "o".into(),
                query: "q".into(),
                evidence,
            }],
        }
    }

    // Offsets based on the documented fixed v1 lengths, not internal
    // implementation pointers. A single proof uses one-byte payload/labels.
    const SINGLE_QUERY_COUNT: usize = 10 + 8 + 1;
    const SINGLE_ID: usize = SINGLE_QUERY_COUNT + 8;
    const SINGLE_FUNCTION_DATA: usize = SINGLE_ID + 8 + 8;
    const SINGLE_TAG: usize = SINGLE_ID + 8 + (8 + 1) * 3;
    const SINGLE_EVIDENCE_COUNT: usize = SINGLE_TAG + 1;

    #[test]
    fn exact_mixed_roundtrip_and_deterministic_content_identity() {
        let proof = mixed();
        let data = encode(&proof).unwrap();
        assert_eq!(&data[..8], MAGIC);
        assert_eq!(
            u16::from_le_bytes(data[8..10].try_into().unwrap()),
            PORTABLE_VERSION
        );
        assert_eq!(encode(&proof).unwrap(), data);
        assert_eq!(decode(&data).unwrap(), proof);
        assert_eq!(encode(&decode(&data).unwrap()).unwrap(), data);
        let mut changed = proof.clone();
        changed.queries[0].query.push('\n');
        assert_ne!(encode(&changed).unwrap(), data);
        let mut changed = proof.clone();
        changed.program[0] ^= 1;
        assert_ne!(encode(&changed).unwrap(), data);
        // A syntactically canonical changed witness remains untrusted
        // evidence; the independent replay checker, not the codec, must
        // reject it if it does not satisfy its query.
        let mut changed = proof.clone();
        let QueryEvidence::Sat(model) = &mut changed.queries[1].evidence else {
            panic!("test fixture")
        };
        model[2].1 = "1".into();
        assert_ne!(encode(&changed).unwrap(), data);
        assert_eq!(decode(&encode(&changed).unwrap()).unwrap(), changed);
    }

    #[test]
    fn empty_query_and_evidence_vectors_are_canonical_when_present() {
        let zero = PortableProof {
            program: vec![1],
            queries: vec![],
        };
        assert_eq!(decode(&encode(&zero).unwrap()).unwrap(), zero);
        for evidence in [
            QueryEvidence::Sat(vec![]),
            QueryEvidence::Unsat(Certificate { branches: vec![] }),
        ] {
            let proof = single(evidence);
            assert_eq!(decode(&encode(&proof).unwrap()).unwrap(), proof);
        }
    }

    #[test]
    fn every_truncation_and_trailing_byte_is_rejected() {
        let bytes = encode(&mixed()).unwrap();
        for end in 0..bytes.len() {
            assert!(decode(&bytes[..end]).is_err(), "prefix {end}");
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        let error = decode(&trailing).unwrap_err();
        assert_eq!(error.kind, EnvelopeErrorKind::TrailingBytes);
        assert_eq!(error.offset, bytes.len());
    }

    #[test]
    fn bad_header_version_tag_utf8_and_untrusted_counts_fail_at_offsets() {
        let original = encode(&single(QueryEvidence::Sat(vec![]))).unwrap();
        let mut bytes = original.clone();
        bytes[0] ^= 1;
        assert_eq!(
            decode(&bytes).unwrap_err(),
            error(0, EnvelopeErrorKind::InvalidHeader)
        );
        let mut bytes = original.clone();
        bytes[8..10].copy_from_slice(&u16::MAX.to_le_bytes());
        assert_eq!(
            decode(&bytes).unwrap_err(),
            error(8, EnvelopeErrorKind::UnsupportedVersion(u16::MAX))
        );
        let mut bytes = original.clone();
        bytes[10..18].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(decode(&bytes).is_err());
        let mut bytes = original.clone();
        bytes[SINGLE_QUERY_COUNT..SINGLE_QUERY_COUNT + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(decode(&bytes).is_err());
        let mut bytes = original.clone();
        bytes[SINGLE_ID..SINGLE_ID + 8].copy_from_slice(&1u64.to_le_bytes());
        assert_eq!(
            decode(&bytes).unwrap_err(),
            error(SINGLE_ID, EnvelopeErrorKind::Noncanonical("query ID"))
        );
        let mut bytes = original.clone();
        bytes[SINGLE_FUNCTION_DATA] = 0xff;
        assert_eq!(
            decode(&bytes).unwrap_err(),
            error(SINGLE_FUNCTION_DATA, EnvelopeErrorKind::InvalidUtf8)
        );
        let mut bytes = original.clone();
        bytes[SINGLE_TAG] = 2;
        assert_eq!(
            decode(&bytes).unwrap_err(),
            error(SINGLE_TAG, EnvelopeErrorKind::InvalidEvidenceTag(2))
        );
        let mut bytes = original;
        bytes[SINGLE_EVIDENCE_COUNT..SINGLE_EVIDENCE_COUNT + 8]
            .copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(decode(&bytes).is_err());
    }

    #[test]
    fn noncanonical_names_values_rows_and_query_order_rejected_by_encoder() {
        for model in [
            vec![("b".into(), "0".into()), ("a".into(), "1".into())],
            vec![("a".into(), "0".into()), ("a".into(), "1".into())],
            vec![("".into(), "1".into())],
            vec![("x".into(), "-0".into())],
            vec![("x".into(), "+1".into())],
            vec![("x".into(), "01".into())],
            vec![("x".into(), "True".into())],
            vec![("x".into(), "170141183460469231731687303715884105728".into())],
        ] {
            assert!(encode(&single(QueryEvidence::Sat(model))).is_err());
        }
        for rows in [
            vec![],
            vec![(1, 0)],
            vec![(1, -1)],
            vec![(MAX_ROWS, 1)],
            vec![(1, 1), (1, 2)],
            vec![(2, 1), (1, 1)],
        ] {
            assert!(
                encode(&single(QueryEvidence::Unsat(Certificate {
                    branches: vec![BranchCertificate { multipliers: rows }],
                })))
                .is_err()
            );
        }
        let mut bad = mixed();
        bad.queries[1].id = 0;
        assert!(encode(&bad).is_err());
        let mut bad = mixed();
        bad.queries[0].query = "z".repeat(MAX_QUERY_BYTES + 1);
        assert!(encode(&bad).is_err());
    }

    #[test]
    fn decoder_independently_rejects_noncanonical_order_and_values() {
        let proof = single(QueryEvidence::Sat(vec![
            ("a".into(), "-1".into()),
            ("b".into(), "0".into()),
        ]));
        let original = encode(&proof).unwrap();
        let first_name = SINGLE_EVIDENCE_COUNT + 8 + 8;
        let first_value = first_name + 1 + 8;
        let second_name = first_value + 2 + 8;
        let mut bytes = original.clone();
        bytes[second_name] = b'a';
        assert_eq!(
            decode(&bytes).unwrap_err().kind,
            EnvelopeErrorKind::Noncanonical("witness name order")
        );
        let mut bytes = original;
        bytes[first_value + 1] = b'0';
        assert_eq!(
            decode(&bytes).unwrap_err().kind,
            EnvelopeErrorKind::Noncanonical("witness value")
        );

        let proof = single(QueryEvidence::Unsat(Certificate {
            branches: vec![BranchCertificate {
                multipliers: vec![(0, 1), (1, 2)],
            }],
        }));
        let original = encode(&proof).unwrap();
        let first_row = SINGLE_EVIDENCE_COUNT + 8 + 8;
        let first_weight = first_row + 8;
        let second_row = first_weight + 16;
        let mut bytes = original.clone();
        bytes[second_row..second_row + 8].copy_from_slice(&0u64.to_le_bytes());
        assert_eq!(
            decode(&bytes).unwrap_err().kind,
            EnvelopeErrorKind::Noncanonical("row multiplier")
        );
        let mut bytes = original;
        bytes[first_weight..first_weight + 16].copy_from_slice(&0i128.to_le_bytes());
        assert_eq!(
            decode(&bytes).unwrap_err().kind,
            EnvelopeErrorKind::Noncanonical("row multiplier")
        );
    }

    #[test]
    fn aggregate_budgets_are_checked_before_collection_growth() {
        let mut b = Budget {
            multipliers: MAX_PORTABLE_MULTIPLIERS - 1,
            witnesses: MAX_TOTAL_WITNESSES - 1,
        };
        assert!(b.multipliers(1, 10).is_ok());
        assert!(b.multipliers(1, 10).is_err());
        assert_eq!(b.multipliers, MAX_PORTABLE_MULTIPLIERS);
        assert!(b.witnesses(1, 20).is_ok());
        assert!(b.witnesses(1, 20).is_err());
        assert_eq!(b.witnesses, MAX_TOTAL_WITNESSES);
    }

    #[test]
    fn local_file_read_is_bounded_and_publication_never_clobbers() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("evidence.rprf");
        let proof = mixed();
        write_file(&path, &proof).unwrap();
        assert_eq!(read_file(&path).unwrap(), proof);
        let original = fs::read(&path).unwrap();
        let changed = single(QueryEvidence::Sat(vec![]));
        assert!(write_file(&path, &changed).is_err());
        assert_eq!(fs::read(&path).unwrap(), original);
        let oversized = dir.path().join("oversized.rprf");
        fs::File::create(&oversized)
            .unwrap()
            .set_len(MAX_PORTABLE_BYTES as u64 + 1)
            .unwrap();
        assert!(read_file(&oversized).unwrap_err().contains("limit"));
        let directory = dir.path().join("folder.rprf");
        fs::create_dir(&directory).unwrap();
        assert!(read_file(&directory).unwrap_err().contains("regular file"));
        let invalid = PortableProof {
            program: vec![],
            queries: vec![],
        };
        let absent = dir.path().join("absent.rprf");
        assert!(write_file(&absent, &invalid).is_err());
        assert!(!absent.exists());
    }
}
