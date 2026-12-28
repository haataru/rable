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
