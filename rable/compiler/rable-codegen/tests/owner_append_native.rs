#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use cranelift_object::object::{Object, ObjectSymbol, read::elf::ElfFile64};
use std::{fs, path::Path, process::Command};

fn build(source: &str, output: &Path) -> Result<(), String> {
    let program = rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?;
    let (function, allowed) =
        rable_mir::byte_buffer::lower_source_multi(&program).map_err(|e| format!("{e:?}"))?;
    let verified =
        rable_logic::verify_byte_buffer_multi(&function, &allowed).map_err(|e| format!("{e:?}"))?;
    rable_codegen::emit_byte_buffer_elf(&verified, output)
}

fn assert_native_exports(path: &Path, bulk: bool, utf8: bool) {
    let bytes = fs::read(path).unwrap();
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
    for (name, expected) in [
        ("rable_buffer_append_from", bulk),
        ("rable_buffer_reserve_additional", bulk),
        ("rable_buffer_utf8_valid", utf8),
    ] {
        let present = elf
            .symbols()
            .any(|s| s.name().is_ok_and(|symbol| symbol == name));
        assert_eq!(present, expected, "{name}");
    }
}

const DROP_ALL: &str = "vec_drop(src); vec_drop(dst); vec_drop(pad);";

// Build an independently readable source fixture whose distinct return codes
// distinguish setup allocation denial from actual append allocation denial.
// A third reserved owner adds address-space pressure without requiring a
// large source program or an initialized padding prefix.
fn pressure_fixture(dst_capacity: Option<u64>) -> String {
    let live_dst = dst_capacity.is_some();
    let mut body = String::new();
    let mut checks = 0;
    let check = |body: &mut String, checks: &mut usize, condition: &str, error: u8| {
        let name = format!("checked{}", *checks);
        *checks += 1;
        body.push_str(&format!(
            "let {name}: bool = {condition}; if {name} {{ }} else {{ {DROP_ALL} return {error}; }}\n"
        ));
    };
    body.push_str("let mut pad: Vec<u8> = vec_empty::<u8>();\n");
    body.push_str("let mut dst: Vec<u8> = vec_empty::<u8>();\n");
    body.push_str("let mut src: Vec<u8> = vec_empty::<u8>();\n");
    // Empty source sentinel must not allocate a destination token.
    body.push_str("let first_empty: bool = vec_try_extend(&mut dst, &src);\n");
    check(&mut body, &mut checks, "first_empty", 99);
    for (owner, capacity) in [("pad", 262_144), ("src", 1)] {
        let name = format!("{owner}_reserved");
        body.push_str(&format!(
            "let {name}: bool = vec_try_reserve(&mut {owner}, {capacity});\n"
        ));
        check(&mut body, &mut checks, &name, 3);
    }
    if let Some(capacity) = dst_capacity {
        body.push_str(&format!(
            "let dst_reserved: bool = vec_try_reserve(&mut dst, {capacity});\n"
        ));
        check(&mut body, &mut checks, "dst_reserved", 3);
        body.push_str("let dst_pushed: bool = vec_try_push(&mut dst, 11);\n");
        check(&mut body, &mut checks, "dst_pushed", 99);
    }
    // A real source mapping with capacity but no initialized bytes is still
    // empty, irrespective of how much spare capacity the destination has.
    body.push_str("let second_empty: bool = vec_try_extend(&mut dst, &src);\n");
    check(&mut body, &mut checks, "second_empty", 99);
    body.push_str("let src_pushed: bool = vec_try_push(&mut src, 22);\n");
    check(&mut body, &mut checks, "src_pushed", 99);
    body.push_str("let copied: bool = vec_try_extend(&mut dst, &src);\n");

    // Source frame is checked on both actual allocation outcomes.
    body.push_str("let source_len: u64 = vec_len(&src);\n");
    check(&mut body, &mut checks, "source_len == 1", 99);
    body.push_str("let source_byte: u8 = vec_at(&src, 0);\n");
    check(&mut body, &mut checks, "source_byte == 22", 99);

    let original_len = u8::from(live_dst);
    body.push_str("if copied {\n");
    body.push_str("let success_len: u64 = vec_len(&dst);\n");
    check(
        &mut body,
        &mut checks,
        &format!("success_len == {}", original_len + 1),
        99,
    );
    body.push_str(&format!(
        "let new_byte: u8 = vec_at(&dst, {original_len});\n"
    ));
    check(&mut body, &mut checks, "new_byte == 22", 99);
    if live_dst {
        body.push_str("let original_byte: u8 = vec_at(&dst, 0);\n");
        check(&mut body, &mut checks, "original_byte == 11", 99);
    }
    body.push_str(&format!("{DROP_ALL} return 1; }}\n"));
    body.push_str("let denied_len: u64 = vec_len(&dst);\n");
    check(
        &mut body,
        &mut checks,
        &format!("denied_len == {original_len}"),
        99,
    );
    if live_dst {
        body.push_str("let denied_byte: u8 = vec_at(&dst, 0);\n");
        check(&mut body, &mut checks, "denied_byte == 11", 99);
    }
    body.push_str(&format!("{DROP_ALL} return 2;\n"));
    format!(
        "#[verified] fn main() -> u8 effects [Alloc] ensures {{ result == 1 || result == 2 || result == 3 }} {{ {body} }}"
    )
}

#[test]
fn vec_append_preserves_peer_on_native_growth_and_real_allocation_denial() {
    let temporary = tempfile::tempdir().unwrap();
    let mut full_denial_limit = None;
    for dst_capacity in [None, Some(1)] {
        let live_dst = dst_capacity.is_some();
        let output = temporary
            .path()
            .join(if live_dst { "grow" } else { "sentinel" });
        build(&pressure_fixture(dst_capacity), &output).unwrap();
        assert_native_exports(&output, true, false);
        assert_eq!(Command::new(&output).status().unwrap().code(), Some(1));

        // The entire initialized source and destination are tiny; a reserve
        // of a third owner makes the replacement mapping fail at a measurable
        // Linux page boundary. Sweep limits rather than assume the runner's
        // ELF/stack footprint. Accept only the explicit append-denial result
        // (2), never initial reservation denial (3) or startup failure.
        let mut saw_append_denial = false;
        for limit in (384 * 1024..=1024 * 1024).rev().step_by(4096) {
            let code = Command::new("prlimit")
                .arg(format!("--as={limit}:{limit}"))
                .arg("--")
                .arg(&output)
                .status()
                .unwrap()
                .code();
            match code {
                Some(1 | 3) => (),
                Some(2) => {
                    saw_append_denial = true;
                    if live_dst {
                        full_denial_limit = Some(limit);
                    }
                    println!(
                        "actual append allocation denial at {limit} bytes, live_dst={live_dst}"
                    );
                    break;
                }
                other => {
                    panic!("unexpected status {other:?} at limit {limit}, live_dst={live_dst}")
                }
            }
        }
        assert!(
            saw_append_denial,
            "no actual append-denial limit, live_dst={live_dst}"
        );
    }

    // Capacity 1 and 2 both occupy one native page. At the real limit
    // where replacing the full destination failed, a destination with
    // one spare byte completes append without allocating a mapping.
    let spare = temporary.path().join("spare");
    build(&pressure_fixture(Some(2)), &spare).unwrap();
    let limit = full_denial_limit.unwrap();
    let status = Command::new("prlimit")
        .arg(format!("--as={limit}:{limit}"))
        .arg("--")
        .arg(&spare)
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(1));
}

fn string_fixture(query: bool) -> String {
    let extra = if query {
        "let query_ok: bool = vec_utf8_valid(&b); if query_ok { } else { vec_drop(b); vec_drop(a); return 99; }"
    } else {
        ""
    };
    format!(
        r#"
#[verified] fn main() -> u8 effects [Alloc]
ensures {{ result == 162 || result == 0 }}
{{
    let mut a: Vec<u8> = vec_empty::<u8>();
    let mut b: Vec<u8> = vec_empty::<u8>();
    let ra: bool = vec_try_reserve(&mut a, 1);
    let rb: bool = vec_try_reserve(&mut b, 2);
    if ra {{
        if rb {{
            let pa: bool = vec_try_push(&mut a, 65);
            let p0: bool = vec_try_push(&mut b, 194);
            let p1: bool = vec_try_push(&mut b, 162);
            {extra}
            let mut left: String = string_from_verified_utf8(a);
            let right: String = string_from_verified_utf8(b);
            let copied: bool = string_try_append(&mut left, &right);
            let right_count: u64 = string_byte_len(&right);
            let same_len: bool = right_count == 2;
            if same_len {{
                let first_right: u8 = string_byte_at(&right, 0);
                let same_byte: bool = first_right == 194;
                if same_byte {{
                    if copied {{
                        let left_count: u64 = string_byte_len(&left);
                        let exact: bool = left_count == 3;
                        if exact {{
                            let last: u8 = string_byte_at(&left, 2);
                            string_drop(right);
                            string_drop(left);
                            return last;
                        }}
                    }}
                    string_drop(right);
                    string_drop(left);
                    return 0;
                }}
            }}
            string_drop(right);
            string_drop(left);
            return 99;
        }}
    }}
    vec_drop(b);
    vec_drop(a);
    return 0;
}}
"#
    )
}

#[test]
fn string_append_preserves_scalar_text_and_selects_exact_runtime_flags() {
    let temporary = tempfile::tempdir().unwrap();
    for query in [false, true] {
        let output = temporary
            .path()
            .join(if query { "combined" } else { "bulk" });
        build(&string_fixture(query), &output).unwrap();
        assert_native_exports(&output, true, query);
        assert_eq!(Command::new(&output).status().unwrap().code(), Some(162));
    }
}

#[test]
fn append_never_accepts_stale_or_aliased_source_owner() {
    let temporary = tempfile::tempdir().unwrap();
    let output = temporary.path().join("not-admitted");
    for bad in [
        "vec_drop(src); let ok: bool = vec_try_extend(&mut dst, &src); vec_drop(dst);",
        "let ok: bool = vec_try_extend(&mut dst, &dst); vec_drop(src); vec_drop(dst);",
    ] {
        let source = format!(
            "#[verified] fn main() -> u8 effects [Alloc] ensures {{ result == 0 }} {{ let mut dst: Vec<u8> = vec_empty::<u8>(); let src: Vec<u8> = vec_empty::<u8>(); {bad} return 0; }}"
        );
        assert!(build(&source, &output).is_err());
        assert!(!output.exists());
    }
}
