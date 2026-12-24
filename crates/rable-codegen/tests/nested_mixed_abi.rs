#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{fs, process::Command};

/// Exact 32 private ABI words: 27 recursively flattened record cells,
/// two disjoint dynamic-slice pointers/lengths and a hidden result pointer.
/// The returned record's last child field comes from the shared slice,
/// while the exclusive slice mutates a nonzero-offset caller-owned cell.
fn source(extra_word: bool) -> String {
    let left_fields = (0..13)
        .map(|i| format!("f{i}:u64"))
        .collect::<Vec<_>>()
        .join(",");
    let right_fields = (0..14)
        .map(|i| format!("f{i}:u64"))
        .collect::<Vec<_>>()
        .join(",");
    let left_values = (0..13)
        .map(|i| format!("f{i}:{}", if i == 0 { 42 } else { i }))
        .collect::<Vec<_>>()
        .join(",");
    let right_values = (0..14)
        .map(|i| format!("f{i}:{}", if i == 13 { 17 } else { i }))
        .collect::<Vec<_>>()
        .join(",");
    let result_values = (0..14)
        .map(|i| {
            if i == 13 {
                "f13:(*s)[0]".to_string()
            } else {
                format!("f{i}:v.right.f{i}")
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let extra_param = if extra_word { ",extra:u64" } else { "" };
    let extra_arg = if extra_word { ",1" } else { "" };
    format!(
        "
      struct Left{{{left_fields}}}
      struct Right{{{right_fields}}}
      struct Big{{left:Left,right:Right}}
      #[total] fn apply(v:Big,d:&mut [i64],s:&[u64]{extra_param})->Big
        requires{{(*d).len()==1 && (*s).len()==1}}
        ensures{{(*d).len()==old(*d).len() && (*d)[0]==-301}}
        ensures{{result.left.f0==old(v).left.f0 && result.right.f13==old(*s)[0]}}
      {{
        (*d)[0]=-301;
        return new Big{{left:v.left,right:new Right{{{result_values}}}}};
      }}
      fn main()->u64 ensures{{result==18446744073709551615}} {{
        let input:Big=new Big{{left:new Left{{{left_values}}},right:new Right{{{right_values}}}}};
        let saved:Big=input;
        let mut d:[i64;3]=[1,2,3];
        let s:[u64;1]=[18446744073709551615];
        let result_value:Big=apply(input,&mut d[1..2],&s[0..1]{extra_arg});
        assert(d[0]==1 && d[1]==-301 && d[2]==3);
        assert(saved.right.f13==17 && input.right.f13==17 && result_value.left.f0==42);
        assert(s[0]==18446744073709551615);
        return result_value.right.f13;
      }}
    "
    )
}

#[test]
fn nested_record_result_with_two_views_exact_32_words_observes_disjoint_effects() {
    let source = source(false);
    let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
    let f = p.functions.iter().find(|f| f.name == "apply").unwrap();
    let record = f.ret.record_layout().unwrap();
    assert_eq!(record.words, 27);
    assert_eq!(record.fields[0].words, 13);
    assert_eq!(record.fields[1].offset, 13);
    assert_eq!(record.fields[1].words, 14);
    let report = rable_logic::verify(&p);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    rable_codegen::emit_elf(&admitted, &file).unwrap();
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

#[test]
fn one_more_word_is_rejected_not_silently_truncated() {
    let source = source(true);
    let errs = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap_err();
    assert!(
        errs.iter()
            .any(|e| e.message.contains("32") && e.message.contains("word")),
        "{errs:?}"
    );
}
