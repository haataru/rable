#![cfg(all(
    feature = "own-o0-partial-shared-slice-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0Route, compile_experimental_own_o0,
    model_experimental_own_o0_partial_shared_slice as model,
};
use rable_logic::VerifiedProgram;

fn proof(source: &str) -> VerifiedProgram {
    let source = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let result = rable_logic::verify(&source);
    result
        .verified
        .unwrap_or_else(|| panic!("{:?}", result.findings))
}
const READ:&str="
#[total] fn inspect(s:&[i16])->i16 requires{1<(*s).len()} ensures{result==old(*s)[1]}{return (*s)[1];}
#[verified] #[total] fn main()->i16 ensures{result==-23456}{
   let a:[i16;4]=[18,-37,102,-23456];let b:[i16;3]=[19,-908,11];
   let lo:u64=1;let hi:u64=3;
   let first:i16=inspect(&a[lo..hi]);let peer:i16=inspect(&b[0..2]);
   return inspect(&a[2..4]);
}";
const LENGTH: &str = "
#[total] fn extent(s:&[u32])->u64 ensures{result==(*s).len()}{return (*s).len();}
#[verified] #[total] fn main()->u64 ensures{result==1}{
   let a:[u32;4]=[101,202,303,404];let b:[u32;3]=[987,654,321];
   let first:u64=extent(&a[1..4]);return extent(&b[2..3]);
}";
#[test]
fn original_partial_view_actual_offset_relative_index_peer_and_repeated_owner_no_launch() {
    let p = proof(READ);
    let detached = proof(READ);
    let value = model(&p).unwrap();
    assert_eq!(&value.bytes()[..4], b"\x7fELF");
    let r = &value.observation().reads;
    let sw = |v: i16| v as i64 as u64;
    assert_eq!(
        r.iter()
            .map(|r| (r.start, r.length, r.index, r.result))
            .collect::<Vec<_>>(),
        [
            (1, 2, Some(1), 102),
            (0, 2, Some(1), sw(-908)),
            (2, 2, Some(1), sw(-23456))
        ]
    );
    assert_eq!(r[0].owner, r[2].owner);
    assert_ne!(r[0].owner, r[1].owner);
    assert_eq!(r[0].owner_words, [18, sw(-37), 102, sw(-23456)]);
    assert_eq!(r[0].owner_words, r[2].owner_words);
    assert_eq!(r[1].owner_words, [19, sw(-908), 11]);
    assert_eq!(value.observation().elf.exit_arg, sw(-23456));
    value.check_binding(&p).unwrap();
    assert!(matches!(
        value.check_binding(&detached),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(compile_experimental_own_o0(&p, OwnO0Route::FixedSharedArray).is_err());
    let p = proof(LENGTH);
    let v = model(&p).unwrap();
    assert_eq!(v.observation().elf.exit_arg, 1);
    assert_eq!(
        v.observation()
            .reads
            .iter()
            .map(|r| (r.start, r.length, r.index, r.result))
            .collect::<Vec<_>>(),
        [(1, 3, None, 3), (2, 1, None, 1)]
    );
    assert_eq!(v.observation().reads[0].owner_words, [101, 202, 303, 404]);
    assert_eq!(v.observation().reads[1].owner_words, [987, 654, 321]);
    v.check_binding(&p).unwrap();
}
#[test]
fn original_partial_view_refuses_proved_full_empty_exclusive_and_other_routes() {
    for s in [
        "#[total] fn extent(s:&[u8])->u64 ensures{result==(*s).len()}{return (*s).len();}
         #[verified] #[total] fn main()->u64 ensures{result==3}{let a:[u8;3]=[2,3,4];return extent(&a[0..3]);}",
        "#[total] fn extent(s:&[u8])->u64 ensures{result==(*s).len()}{return (*s).len();}
         #[verified] #[total] fn main()->u64 ensures{result==0}{let a:[u8;3]=[2,3,4];return extent(&a[2..2]);}",
        "#[total] fn extent(s:&mut [u8])->u64 ensures{result==old(*s).len() && (*s).len()==old(*s).len()}{return (*s).len();}
         #[verified] #[total] fn main()->u64 ensures{result==1}{let mut a:[u8;3]=[2,3,4];return extent(&mut a[1..2]);}",
        "#[verified] #[total] fn main()->u64 ensures{result==11}{return 11;}"
    ]{
        assert!(matches!(model(&proof(s)),Err(OwnO0Error::RouteRejected(_))));
    }
}
