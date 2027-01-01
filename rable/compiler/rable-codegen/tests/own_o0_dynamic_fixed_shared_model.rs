#![cfg(all(
    feature = "own-o0-dynamic-fixed-shared-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0Route, compile_experimental_own_o0,
    model_experimental_own_o0_dynamic_fixed_shared_array as model,
};
use rable_logic::VerifiedProgram;
fn proof(src: &str) -> VerifiedProgram {
    let lowered = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let result = rable_logic::verify(&lowered);
    result
        .verified
        .unwrap_or_else(|| panic!("{:?}", result.findings))
}
const CHAIN:&str="
#[total] fn inspect(a:&[u64;4],idx:u64)->u64 requires{idx<(*a).len()} ensures{result==old(*a)[idx]}{return (*a)[idx];}
#[verified] #[total] fn main()->u64 ensures{result==18446744073709551614}{
 let a:[u64;4]=[2,99,1,77];let b:[u64;4]=[5,7,18446744073709551614,13];
 let first:u64=inspect(&a,0);
 let next:u64=inspect(&a,first);
 let again:u64=inspect(&a,next);
 return inspect(&b,first);
}";
const SIGNED:&str="
#[total] fn inspect(a:&[i16;3],i:u64)->i16 requires{i<3} ensures{result==old(*a)[i]}{return (*a)[i];}
#[verified] #[total] fn main()->i16 ensures{result==-32768}{
 let a:[i16;3]=[16,-32768,91];let b:[i16;3]=[23,-42,17];let idx:u64=2;
 let first:i16=inspect(&b,idx);return inspect(&a,1);
}";
#[test]
fn original_dynamic_fixed_pair_uses_prior_runtime_result_as_later_index_and_full_peer_values() {
    let p = proof(CHAIN);
    let other = proof(CHAIN);
    let value = model(&p).unwrap();
    assert_eq!(&value.bytes()[..4], b"\x7fELF");
    let r = &value.observation().reads;
    assert_eq!(
        r.iter().map(|r| (r.index, r.result)).collect::<Vec<_>>(),
        [(0, 2), (2, 1), (1, 99), (2, u64::MAX - 1)]
    );
    assert_eq!(r[0].owner, r[1].owner);
    assert_eq!(r[1].owner, r[2].owner);
    assert_ne!(r[2].owner, r[3].owner);
    assert_eq!(r[0].words, [2, 99, 1, 77]);
    assert_eq!(r[0].words, r[2].words);
    assert_eq!(r[3].words, [5, 7, u64::MAX - 1, 13]);
    assert_eq!(value.observation().elf.exit_arg, u64::MAX - 1);
    value.check_binding(&p).unwrap();
    assert!(matches!(
        value.check_binding(&other),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(compile_experimental_own_o0(&p, OwnO0Route::FixedSharedArray).is_err());
    let p = proof(SIGNED);
    let v = model(&p).unwrap();
    let r = &v.observation().reads;
    assert_eq!(
        r.iter().map(|r| (r.index, r.result)).collect::<Vec<_>>(),
        [(2, 17), (1, (-32768i64) as u64)]
    );
    assert_eq!(v.observation().elf.exit_arg, (-32768i64) as u64);
    assert_eq!(r[0].words, [23, (-42i64) as u64, 17]);
    assert_eq!(r[1].words, [16, (-32768i64) as u64, 91]);
    v.check_binding(&p).unwrap();
}
#[test]
fn original_dynamic_fixed_pair_refuses_shared_constant_exclusive_slice_or_wrong_source_bound() {
    for s in [
 "#[total] fn inspect(a:&[u8;2])->u8 ensures{result==(*a)[1]}{return (*a)[1];}
  #[verified] #[total] fn main()->u8 ensures{result==3}{let a:[u8;2]=[2,3];return inspect(&a);}",
 "#[total] fn inspect(a:&[u8;2],idx:u64)->u8 requires{idx<1} ensures{result==old(*a)[idx]}{return (*a)[idx];}
  #[verified] #[total] fn main()->u8 ensures{result==2}{let a:[u8;2]=[2,3];return inspect(&a,0);}",
 "#[total] fn inspect(a:&mut [u8;2],idx:u64)->u8 requires{idx<2} ensures{result==old(*a)[idx]&&(*a)[0]==old(*a)[0]&&(*a)[1]==old(*a)[1]}{return (*a)[idx];}
  #[verified] #[total] fn main()->u8 ensures{result==3}{let mut a:[u8;2]=[2,3];return inspect(&mut a,1);}",
 "#[total] fn inspect(a:&[u8],idx:u64)->u8 requires{idx<(*a).len()} ensures{result==old(*a)[idx]}{return (*a)[idx];}
  #[verified] #[total] fn main()->u8 ensures{result==3}{let a:[u8;2]=[2,3];return inspect(&a[0..2],1);}"
 ]{
  assert!(matches!(model(&proof(s)),Err(OwnO0Error::RouteRejected(_))));
 }
}
