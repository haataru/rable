#![cfg(all(
    feature = "own-o0-typed-append-model",
    target_os = "linux",
    target_arch = "x86_64"
))]

// Normal library dependency. Vary actual payload, helper and source status
// rather than requiring any fixed original fixture identity.
use rable_codegen::{
    OwnO0Error, OwnO0TypedAppendOutcome, OwnO0TypedAppendRuntimeCorrespondence,
    compile_experimental_own_typed_append_linked, validate_experimental_own_typed_append_model,
};
use rable_logic::{
    VerifiedSequenceModule, prepare_composed_text_append_layout, prepare_composed_text_graph,
    prepare_composed_text_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence;
use rable_semantics::{ResourceFixtureAllocation as A, TextAppendAllocation, TextAppendRoute};
use std::collections::BTreeSet;

fn prove(source: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

fn source(dst: [u8; 2], suffix: [u8; 3]) -> String {
    format!(
        r#"
#[verified] fn transfer(t:String)->String effects [Alloc]
ensures{{proof_same_owner(result,old(t))}}
ensures{{proof_cap(result)==proof_cap(old(t)) && proof_prefix(result)==proof_prefix(old(t))}}
{{return t;}}
#[verified] fn main()->u8 effects [Alloc] ensures{{result==15 || result==16 || result==17 || result==58}} {{
 let mut a:Vec<u8>=vec_empty::<u8>();
 let mut b:Vec<u8>=vec_empty::<u8>();
 let peer:Vec<u16>=vec_empty::<u16>();
 let first:bool=vec_try_reserve(&mut a,2);
 if first{{}}else{{vec_drop(a);vec_drop(b);vec_drop(peer);return 15;}}
 let second:bool=vec_try_reserve(&mut b,3);
 if second{{}}else{{vec_drop(a);vec_drop(b);vec_drop(peer);return 16;}}
 let a0:bool=vec_try_push(&mut a,{});
 let a1:bool=vec_try_push(&mut a,{});
 let b0:bool=vec_try_push(&mut b,{});
 let b1:bool=vec_try_push(&mut b,{});
 let b2:bool=vec_try_push(&mut b,{});
 match string_try_from_utf8(a) {{
 Result::<String,Vec<u8>>::Ok(t)=>{{
   let mut dst:String=transfer(t);
   match string_try_from_utf8(b) {{
   Result::<String,Vec<u8>>::Ok(src)=>{{
     let appended:bool=string_try_append(&mut dst,&src);
     if appended {{let last:u8=string_byte_at(&dst,4);let source_last:u8=string_byte_at(&src,2);string_drop(dst);string_drop(src);vec_drop(peer);return 58;}}
     else {{let last:u8=string_byte_at(&dst,1);let source_last:u8=string_byte_at(&src,2);string_drop(dst);string_drop(src);vec_drop(peer);return 17;}}
   }},
   Result::<String,Vec<u8>>::Err(raw)=>{{vec_drop(raw);string_drop(dst);vec_drop(peer);return 99;}},
   }}
 }},
 Result::<String,Vec<u8>>::Err(raw)=>{{vec_drop(raw);vec_drop(b);vec_drop(peer);return 99;}},
 }}
}}
"#,
        dst[0], dst[1], suffix[0], suffix[1], suffix[2]
    )
}

#[test]
fn normal_library_models_distinct_append_proofs_growth_denial_and_short_histories() {
    for (dst, suffix) in [([195, 169], [226, 130, 173]), ([194, 161], [227, 129, 130])] {
        let p = prove(&source(dst, suffix));
        let graph = prepare_composed_text_graph(&p).unwrap();
        let layout = prepare_composed_text_append_layout(&graph).unwrap();
        let report = validate_experimental_own_typed_append_model(&layout).unwrap();
        report.check_binding(&layout).unwrap();
        assert_eq!(
            report.runtime_correspondence(),
            OwnO0TypedAppendRuntimeCorrespondence {
                functions: 11,
                relative_text: 179,
                absolute_text: 16,
                signed_absolute_text: 48,
                state_bytes: 520,
                table_bytes: 63,
                linked_rodata_bytes: 63,
                alignment_padding_bytes: 0,
                original_unwind_references: 11,
            }
        );
        assert_eq!(report.history_counts(), (8, 7));
        assert_eq!(report.modeled_normal_status(), 58);
        assert_eq!(report.checked_statuses(), &BTreeSet::from([15, 16, 17, 58]));
        let detached = prepare_composed_text_append_layout(&graph).unwrap();
        assert!(matches!(
            report.check_binding(&detached),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert!(prepare_composed_text_machine_layout(&graph).is_err());
        for (allocation, expected, success, status) in [
            (
                A::Available,
                [dst.as_slice(), suffix.as_slice()].concat(),
                1,
                58,
            ),
            (A::Denied, dst.to_vec(), 0, 17),
        ] {
            let item = report
                .histories()
                .iter()
                .find(|h| h.schedule() == [A::Available, A::Available, allocation])
                .unwrap();
            let OwnO0TypedAppendOutcome::Returned(actual) = item.outcome() else {
                panic!("full schedule did not return");
            };
            assert_eq!(actual.text.elf.exit_arg, status);
            let [append] = actual.appends.as_slice() else {
                panic!("one exact append expected");
            };
            assert_eq!(append.success, success);
            assert_ne!(append.destination.id, append.source.id);
            let src_before = append
                .before
                .iter()
                .find(|h| h.id == append.source.id)
                .unwrap();
            let dst_before = append
                .before
                .iter()
                .find(|h| h.id == append.destination.id)
                .unwrap();
            let dst_after = append
                .after
                .iter()
                .find(|h| h.id == append.destination.id)
                .unwrap();
            assert_eq!(src_before.bytes, suffix);
            assert_eq!(dst_before.bytes, dst);
            assert_eq!(dst_after.bytes, expected);
            assert!(append.after.contains(src_before));
            assert!(
                append
                    .before
                    .iter()
                    .filter(|h| h.id != append.destination.id)
                    .all(|h| append.after.contains(h))
            );
            match (&append.route, allocation) {
                (
                    TextAppendRoute::Runtime {
                        allocation: Some(TextAppendAllocation::Available),
                        reply: 0,
                        args,
                        ..
                    },
                    A::Available,
                )
                | (
                    TextAppendRoute::Runtime {
                        allocation: Some(TextAppendAllocation::Denied),
                        reply: -7,
                        args,
                        ..
                    },
                    A::Denied,
                ) => {
                    assert_eq!(*args, [append.destination.token, append.source.token, 0, 3]);
                }
                _ => panic!("unexpected append allocation route"),
            }
        }
        let missing = report
            .histories()
            .iter()
            .find(|h| h.schedule() == [A::Available; 2])
            .unwrap();
        assert!(matches!(
            missing.outcome(),
            OwnO0TypedAppendOutcome::Incomplete { consumed: 2, .. }
        ));
        let short = report
            .histories()
            .iter()
            .find(|h| h.schedule() == [A::Denied])
            .unwrap();
        assert!(
            matches!(short.outcome(), OwnO0TypedAppendOutcome::Returned(actual) if actual.text.elf.exit == 15)
        );
    }
}

#[test]
fn normal_library_append_rejects_false_source_proof_and_text_without_append() {
    let invalid = source([195, 169], [226, 130, 173]).replace("result==58", "result==59");
    let lowered = owned_sequence::lower_module(&rable_syntax::parse(&invalid).unwrap()).unwrap();
    assert!(verify_sequence_module(&lowered).is_err());
    let ordinary = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==11 || result==57 || result==58} {
 let mut a:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut a,2);
 if ready{}else{vec_drop(a);return 11;}
 let x:bool=vec_try_push(&mut a,195);
 let y:bool=vec_try_push(&mut a,169);
 match string_try_from_utf8(a) {
 Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);return 57;},
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);return 58;},
 }
}
"#;
    let proof = prove(ordinary);
    let graph = prepare_composed_text_graph(&proof).unwrap();
    assert!(prepare_composed_text_machine_layout(&graph).is_ok());
    assert!(prepare_composed_text_append_layout(&graph).is_err());
}

#[test]
fn normal_library_immutable_append_artifact_replays_distinct_sources() {
    let a = prove(&source([195, 169], [226, 130, 173]));
    let b = prove(&source([194, 161], [227, 129, 130]));
    let ga = prepare_composed_text_graph(&a).unwrap();
    let gb = prepare_composed_text_graph(&b).unwrap();
    let pa = prepare_composed_text_append_layout(&ga).unwrap();
    let pb = prepare_composed_text_append_layout(&gb).unwrap();
    let aa = compile_experimental_own_typed_append_linked(&pa).unwrap();
    let ab = compile_experimental_own_typed_append_linked(&pb).unwrap();
    aa.check_binding(&pa).unwrap();
    ab.check_binding(&pb).unwrap();
    assert_eq!(aa.report().history_counts(), (8, 7));
    assert_eq!(ab.report().history_counts(), (8, 7));
    assert_eq!(
        aa.report().checked_statuses(),
        ab.report().checked_statuses()
    );
    assert_eq!(
        aa.report().modeled_normal_status(),
        ab.report().modeled_normal_status()
    );
    assert_eq!(
        aa.report().runtime_correspondence(),
        ab.report().runtime_correspondence()
    );
    assert_ne!(aa.bytes(), ab.bytes());
    assert!(aa.check_binding(&pb).is_err());
    let duplicate = prepare_composed_text_append_layout(&ga).unwrap();
    assert!(aa.check_binding(&duplicate).is_err());
    assert!(prepare_composed_text_machine_layout(&ga).is_err());
}
