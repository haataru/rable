#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{fs, process::Command};

/// A nested owned subrecord is replaced on every bounded loop iteration by
/// the result of an internal helper that also writes through a distinct,
/// nonzero-offset dynamic exclusive array view. Assert full frame invariants
/// and a prior deep value snapshot, not inferred record/array equality.
#[test]
fn nested_subrecord_replacement_and_exclusive_slice_effect_compose_in_total_loop() {
    let source="
      struct Cursor{count:u64, high:u64}
      struct State{cursor:Cursor,ready:bool,tail:i64}
      #[total] fn advance(a:&mut [u64])->Cursor
        requires{(*a).len()==1 && (*a)[0]<3}
        ensures{(*a).len()==old(*a).len() && (*a)[0]==old(*a)[0]+1}
        ensures{result.count==(*a)[0] && result.high==18446744073709551615}
      {
        (*a)[0]=(*a)[0]+1;
        return new Cursor{count:(*a)[0],high:18446744073709551615};
      }
      #[total] fn main()->u64 ensures{result==18446744073709551615} {
        let mut a:[u64;3]=[11,0,22];
        let mut state:State=new State{cursor:new Cursor{count:0,high:18446744073709551615},ready:true,tail:-301};
        let saved:State=state;
        let mut i:u64=0;
        while i<3
          invariant{i<=3}
          invariant{a[0]==11 && a[1]==i && a[2]==22}
          invariant{state.cursor.count==i && state.cursor.high==18446744073709551615}
          invariant{state.ready && state.tail==-301}
          decreases{3-i}
        {
          state.cursor=advance(&mut a[1..2]);
          i=i+1;
        }
        assert(state.cursor.count==3 && a[1]==3 && state.ready && state.tail==-301);
        assert(a[0]==11 && a[2]==22);
        assert(saved.cursor.count==0 && saved.cursor.high==18446744073709551615 && saved.ready && saved.tail==-301);
        return state.cursor.high;
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    rable_codegen::emit_elf(&sealed, &file).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let decoded = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &decoded).unwrap();
    assert_eq!(decoded.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}
