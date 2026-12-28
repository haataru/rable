//! Non-executable compiler-shaped output fixture, exact source and transport.
use rable_logic::file_fold::{
    PathBufferEvaluationError, PathImageEvaluationError, VerifiedPathImage, verify_path_image,
};
use rable_mir::pure_file_fold::lower_path_image_standalone;
use rable_semantics::path_file_report_reference::{
    Close, Completion, CreateNew, Owner, Read, ReadOpen, Schedule, Transport, Write,
};

const SOURCE: &str = r#"
struct Program{words:[u16;16],used:u64,error:u8}
struct ImageWord{bits:u64,total:u64,error:u8}
#[verified] #[total]
fn compile(src:[u64;8],used:u64)->Program requires{used<=64} {
    let a:u16=cast::<u16>(src[0]%65536);
    let b:u16=cast::<u16>(src[7]%65536);
    let mut count:u64=4;
    if used>=32 {count=32;}
    let mut error:u8=0;
    if src[0]%256==255 {error=4;}
    return new Program{words:[a,b,2,3,4,5,6,7,8,9,10,11,12,13,14,15],used:count,error:error};
}
#[verified] #[total]
fn pack(words:[u16;16])->[u64;4]{
    let p0:u64=cast::<u64>(words[0])+cast::<u64>(words[1])*65536+cast::<u64>(words[2])*4294967296+cast::<u64>(words[3])*281474976710656;
    let p1:u64=cast::<u64>(words[4])+cast::<u64>(words[5])*65536+cast::<u64>(words[6])*4294967296+cast::<u64>(words[7])*281474976710656;
    let p2:u64=cast::<u64>(words[8])+cast::<u64>(words[9])*65536+cast::<u64>(words[10])*4294967296+cast::<u64>(words[11])*281474976710656;
    let p3:u64=cast::<u64>(words[12])+cast::<u64>(words[13])*65536+cast::<u64>(words[14])*4294967296+cast::<u64>(words[15])*281474976710656;
    return [p0,p1,p2,p3];
}
#[verified] #[total]
fn emit_word(code:[u64;4],used:u64,index:u64)->ImageWord {
    if used<4 || used>32 || used%2!=0 {return new ImageWord{bits:0,total:0,error:1};}
    if code[0]%65536==7 && index==22 {return new ImageWord{bits:0,total:0,error:2};}
    let total:u64=184+8*(used/2);
    if index>=total>>3 {return new ImageWord{bits:0,total:total,error:0};}
    return new ImageWord{bits:code[index%4],total:total,error:0};
}
"#;
fn make(source: &str) -> VerifiedPathImage {
    verify_path_image(&lower_path_image_standalone(&rable_syntax::parse(source).unwrap()).unwrap())
        .unwrap()
}
fn schedule<'a>(reads: &'a [Read<'a>], writes: &'a [Write]) -> Schedule<'a> {
    Schedule {
        input_path: b"unit.rb",
        output_path: b"image.bin",
        open: Some(ReadOpen::Opened),
        reads,
        reader_close: Some(Close::Closed),
        create: Some(CreateNew::Created),
        writes,
        writer_close: Some(Close::Closed),
    }
}
fn expected(data: &[u8]) -> Vec<u8> {
    let mut bytes = [0u8; 64];
    bytes[..data.len()].copy_from_slice(data);
    let words = [
        u16::from_le_bytes([bytes[0], bytes[1]]),
        u16::from_le_bytes([bytes[56], bytes[57]]),
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
    ];
    let encoded = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    let n = if data.len() >= 32 { 312 } else { 200 };
    encoded.iter().cycle().take(n).copied().collect()
}
#[test]
fn actual_word_accessor_exact_full_small_and_fragmented_images() {
    let proof = make(SOURCE);
    let input: Vec<_> = (0..64).map(|i| (i * 197 + 19) as u8).collect();
    for used in [0, 1, 31, 32, 63, 64] {
        let expected = expected(&input[..used]);
        for split in [1, 7, 16] {
            let mut reads = input[..used]
                .chunks(split)
                .map(Read::Data)
                .collect::<Vec<_>>();
            reads.push(Read::Eof);
            let writes = (0..expected.len() / 8)
                .flat_map(|_| [Write::Progress(3), Write::Progress(5)])
                .collect::<Vec<_>>();
            let r = proof.interpret(schedule(&reads, &writes)).unwrap();
            assert_eq!(r.transport.completion, Completion::Returned(0));
            assert_eq!(r.transport.delivered, expected);
            assert_eq!(r.words.len(), 39);
            for (i, word) in r.words.iter().enumerate() {
                assert_eq!(word.index, i as u64);
                assert_eq!(word.total, expected.len() as u64);
                let bytes = expected.get(i * 8..i * 8 + 8);
                assert_eq!(word.bits.to_le_bytes().as_slice(), bytes.unwrap_or(&[0; 8]));
            }
            assert!(r.transport.writes.iter().all(|w| w.requested.len() <= 8));
        }
    }
}
#[test]
fn image_failures_before_creation_and_exact_partial_output() {
    let proof = make(SOURCE);
    for (input, error) in [
        (
            &[255][..],
            PathImageEvaluationError::Compile(PathBufferEvaluationError::Compiler(4)),
        ),
        (
            &[7][..],
            PathImageEvaluationError::Emitter {
                index: 22,
                error: 2,
            },
        ),
    ] {
        let r = proof
            .interpret(schedule(&[Read::Data(input), Read::Eof], &[]))
            .unwrap();
        assert_eq!(r.transport.completion, Completion::Computation(error));
        assert!(r.transport.reader_retired && !r.transport.created);
        assert!(r.transport.create.is_none() && r.transport.proposed.is_none());
        assert_eq!(r.words.len(), if input[0] == 7 { 23 } else { 0 });
    }
    let input = [17u8; 64];
    let mut reads = input.chunks(16).map(Read::Data).collect::<Vec<_>>();
    reads.push(Read::Eof);
    let expected = expected(&input);
    for position in [0, 1, 7, 8, 9, 199, 200, 311] {
        let mut writes = vec![Write::Progress(1); position];
        writes.push(Write::ZeroProgress);
        let r = proof.interpret(schedule(&reads, &writes)).unwrap();
        assert_eq!(
            r.transport.completion,
            Completion::Transport(Transport::WriteZeroProgress)
        );
        assert_eq!(r.transport.delivered, expected[..position]);
        assert_eq!(r.transport.owner, Owner::None);
        assert!(r.transport.created && r.transport.writer_retired);
        assert_eq!(r.words.len(), 39);
    }
    let mut s = schedule(&reads, &[]);
    s.create = Some(CreateNew::Exists);
    let r = proof.interpret(s).unwrap();
    assert_eq!(
        r.transport.completion,
        Completion::Transport(Transport::OutputExists)
    );
    assert!(!r.transport.created);
    let mut s = schedule(&reads, &[]);
    s.reader_close = Some(Close::Error);
    let r = proof.interpret(s).unwrap();
    assert!(r.compile.is_none() && r.words.is_empty() && !r.transport.created);
}
#[test]
fn image_rejects_bad_pack_inconsistent_extent_and_unproved_output() {
    let bad_pack = make(&SOURCE.replace("return [p0,p1,p2,p3]", "return [p1,p0,p2,p3]"));
    let r = bad_pack
        .interpret(schedule(&[Read::Data(b"test"), Read::Eof], &[]))
        .unwrap();
    assert_eq!(
        r.transport.completion,
        Completion::Computation(PathImageEvaluationError::PackMismatch)
    );
    assert!(!r.transport.created);
    // Valid per-call extent and inactive contracts, but inconsistent with
    // the sealed image geometry. Runtime comparison rejects before create.
    let bad_extent = make(
        &SOURCE
            .replace("184+8*(used/2)", "192+8*(used/2)")
            .replace("if used<4 || used>32", "if used<4 || used>30"),
    );
    let r = bad_extent
        .interpret(schedule(&[Read::Data(b"test"), Read::Eof], &[]))
        .unwrap();
    assert_eq!(
        r.transport.completion,
        Completion::Computation(PathImageEvaluationError::Extent {
            index: 0,
            expected: 200,
            actual: 208
        })
    );
    assert!(!r.transport.created);
    let false_source = SOURCE.replace("184+8*(used/2)", "400+8*(used/2)");
    let plan = lower_path_image_standalone(&rable_syntax::parse(&false_source).unwrap()).unwrap();
    assert!(verify_path_image(&plan).is_err());
}

// Independent source replay compared to a separately driven synthetic raw
// transcript. These are comparison-unit fixtures, not a decoded CPU run.
#[test]
fn path_image_source_comparison_accepts_exact_transcript_and_rejects_mutations() {
    use rable_logic::file_fold::compare_path_image_transport;
    use rable_semantics::{
        FileClosePolicy, FileOpenPolicy, PathPairClassification, PathPairStartObservation,
        path_image_transport as a,
    };
    const IN: &[u8] = b"unit.rb";
    const OUT: &[u8] = b"image.bin";
    const READER: u64 = 1 << 63 | 1;
    const WRITER: u64 = 3 << 62 | 1;
    const CWD: u64 = (-100i64) as u64;
    const READ_FLAGS: u64 = 0o10000000 | 0o400000 | 0o2000000;
    const CREATE_FLAGS: u64 = 1 | 0o100 | 0o200 | 0o400000 | 0o2000000 | 0o400;
    let proof = make(SOURCE);
    let reads = [
        a::PathImageRead::Data(b"abc"),
        a::PathImageRead::Eof,
        a::PathImageRead::Data(b"unused"),
    ];
    let writes = [
        a::PathImageWrite::Progress(3),
        a::PathImageWrite::Zero,
        a::PathImageWrite::Progress(1),
    ];
    let policy = a::PathImageTransportPolicy {
        argc: 3,
        input: IN,
        output: OUT,
        open: Some(FileOpenPolicy::Opened),
        reads: &reads,
        reader_close: Some(FileClosePolicy::Closed),
        create: Some(a::PathWriterCreate::Created),
        writes: &writes,
        writer_close: Some(FileClosePolicy::Closed),
    };
    let snapshot = |p: &[u8]| {
        let mut out = [0; 32];
        out[..p.len()].copy_from_slice(p);
        out
    };
    let start = PathPairStartObservation {
        argc_ok: true,
        input: snapshot(IN),
        output: snapshot(OUT),
        input_len: IN.len() as u64,
        output_len: OUT.len() as u64,
        reference_classification: PathPairClassification::Distinct,
        instructions: 40,
        input_examined: IN.len() + 1,
        output_examined: OUT.len() + 1,
    };
    fn b(token: u64, cap: usize, bytes: &[u8]) -> a::PathImageBuffer<'_> {
        a::PathImageBuffer {
            token,
            base: token * 4096,
            capacity: cap,
            initialized: bytes,
        }
    }
    fn opened<'a>(
        policy: a::PathImageTransportPolicy<'a>,
        start: PathPairStartObservation,
    ) -> a::PathImageTransportLedger<'a> {
        let mut l = a::PathImageTransportLedger::new(policy, start).unwrap();
        l.validate_paths(0, Some(b(1, 32, IN)), Some(b(2, 32, OUT)))
            .unwrap();
        l.reader_path(b(1, 32, IN)).unwrap();
        l.openat(CWD, IN, READ_FLAGS, 0).unwrap();
        l.statx(17, b"", 0x1100, 0x101).unwrap();
        l.fstatfs(17).unwrap();
        l.openat(CWD, b"/proc/self/fd", 0o10000000 | 0o200000 | 0o2000000, 0)
            .unwrap();
        l.fstatfs(31).unwrap();
        l.openat(31, b"17", 0o2000000 | 0o4000 | 0o400, 0).unwrap();
        l.statx(42, b"", 0x1100, 0x101).unwrap();
        l.fstatfs(42).unwrap();
        l.close_fd(31).unwrap();
        l.close_fd(17).unwrap();
        l.reader_open_return(READER).unwrap();
        l
    }
    fn computed(l: &mut a::PathImageTransportLedger<'_>) -> Vec<u8> {
        l.read_request(42, READER, b(3, 64, b""), 3 * 4096, 16)
            .unwrap();
        l.read_return(3, b(3, 64, b"abc")).unwrap();
        l.read_request(42, READER, b(3, 64, b"abc"), 3 * 4096 + 3, 16)
            .unwrap();
        l.read_return(0, b(3, 64, b"abc")).unwrap();
        l.close_fd(42).unwrap();
        l.reader_close_return(0).unwrap();
        // Direct literal source arithmetic, not proof replay used to form
        // actual results. Fixed SOURCE packs sixteen known u16 values.
        let words: [u16; 16] = [0x6261, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
        let packed: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let code = std::array::from_fn(|i| {
            u64::from_le_bytes(packed[8 * i..8 * i + 8].try_into().unwrap())
        });
        let p = a::PathImagePrepared {
            code,
            used: 4,
            total: 200,
            source_error: 0,
            target_error: 0,
        };
        l.prepare([0x636261, 0, 0, 0, 0, 0, 0, 0], 3, p).unwrap();
        for index in 0..39 {
            l.word(
                p,
                a::PathImageWordRecord {
                    index,
                    bits: if index < 25 { code[index % 4] } else { 0 },
                    total: 200,
                    source_error: 0,
                    target_error: 0,
                },
            )
            .unwrap();
        }
        let bytes: Vec<u8> = packed.into_iter().cycle().take(200).collect();
        assert_eq!(bytes, expected(b"abc"));
        bytes
    }
    let mut l = opened(policy, start.clone());
    let image = computed(&mut l);
    l.writer_path(b(2, 32, OUT)).unwrap();
    l.openat(CWD, OUT, CREATE_FLAGS, 0o600).unwrap();
    l.statx(53, b"", 0x1100, 0x101).unwrap();
    l.fstatfs(53).unwrap();
    l.writer_create_return(WRITER).unwrap();
    l.write_request(53, WRITER, b(5, 312, &image), 0, 5 * 4096, 8)
        .unwrap();
    l.write_return(3, b(5, 312, &image)).unwrap();
    l.write_request(53, WRITER, b(5, 312, &image), 3, 5 * 4096 + 3, 5)
        .unwrap();
    l.write_return(0, b(5, 312, &image)).unwrap();
    l.close_fd(53).unwrap();
    l.writer_close_return(0).unwrap();
    let observation = l.finish(Some(137)).unwrap();
    compare_path_image_transport(&proof, policy, &observation).unwrap();
    assert_eq!(observation.unused_reads, 1);
    assert_eq!(observation.unused_writes, 1);
    for mutated in [0, 1, 2, 3, 4, 5, 6] {
        let mut o = observation.clone();
        match mutated {
            0 => o.prepare_input.as_mut().unwrap().words[0] ^= 1,
            1 => o.prepared.as_mut().unwrap().code[0] ^= 1,
            2 => o.words[38].bits = 1,
            3 => o.writes[0].accepted[0] ^= 1,
            4 => o.reader_descriptors.pop().map(|_| ()).unwrap(),
            5 => o.unused_reads = 0,
            6 => o.stop = a::PathImageTransportStop::Returned(0),
            _ => unreachable!(),
        }
        assert!(
            compare_path_image_transport(&proof, policy, &o).is_err(),
            "mutated case {mutated}"
        );
    }

    let rejected = a::PathImageTransportPolicy {
        create: Some(a::PathWriterCreate::CreatedRejected(
            a::PathWriterReject::Stat,
        )),
        writer_close: None,
        ..policy
    };
    let mut l = opened(rejected, start);
    computed(&mut l);
    l.writer_path(b(2, 32, OUT)).unwrap();
    l.openat(CWD, OUT, CREATE_FLAGS, 0o600).unwrap();
    l.statx(53, b"", 0x1100, 0x101).unwrap();
    assert_eq!(
        l.close_fd(53).unwrap(),
        a::PathImageReply::Missing(a::PathImageStage::WriterClose)
    );
    let mut o = l.finish(None).unwrap();
    compare_path_image_transport(&proof, rejected, &o).unwrap();
    assert_eq!(o.owner, a::PathImageOwner::WriterPrivate);
    o.owner = a::PathImageOwner::Writer;
    assert!(compare_path_image_transport(&proof, rejected, &o).is_err());

    let arity = a::PathImageTransportPolicy { argc: 2, ..policy };
    let start = PathPairStartObservation {
        argc_ok: false,
        input: [0; 32],
        output: [0; 32],
        input_len: 0,
        output_len: 0,
        reference_classification: PathPairClassification::WrongArity,
        instructions: 15,
        input_examined: 0,
        output_examined: 0,
    };
    let mut l = a::PathImageTransportLedger::new(arity, start).unwrap();
    l.validate_paths(141, None, None).unwrap();
    let mut o = l.finish(Some(141)).unwrap();
    compare_path_image_transport(&proof, arity, &o).unwrap();
    o.created = true;
    assert!(compare_path_image_transport(&proof, arity, &o).is_err());
}
