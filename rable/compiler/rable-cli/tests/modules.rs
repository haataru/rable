use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/modules/demo/main.rb")
}
fn verify(path: &Path) -> Output {
    rable()
        .arg("verify")
        .arg(path)
        .arg("--json")
        .output()
        .unwrap()
}
fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}
fn write(dir: &Path, path: &str, data: &str) -> PathBuf {
    let path = dir.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, data).unwrap();
    path
}
fn expect_error(path: &Path, reason: &str) -> String {
    let first = verify(path);
    let output = text(&first);
    assert_eq!(first.status.code(), Some(1), "{output}");
    assert!(first.stderr.is_empty(), "{output}");
    assert!(output.contains("\"status\":\"error\""), "{output}");
    assert!(output.contains(reason), "{output}");
    assert_eq!(
        first.stdout,
        verify(path).stdout,
        "nondeterministic diagnostic"
    );
    output
}

#[test]
fn real_project_verifies_and_report_is_deterministic() {
    let first = verify(&example());
    assert!(first.status.success(), "{}", text(&first));
    assert_eq!(first.stdout, verify(&example()).stdout);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn real_project_build_run_and_validate() {
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("demo");
    let build = rable()
        .arg("build")
        .arg(example())
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", text(&build));
    assert_eq!(&fs::read(&exe).unwrap()[..4], b"\x7fELF");
    assert_eq!(Command::new(exe).status().unwrap().code(), Some(42));
    let run = rable().arg("run").arg(example()).output().unwrap();
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    let validation = rable().arg("validate").arg(example()).output().unwrap();
    assert!(validation.status.success(), "{}", text(&validation));
    assert!(text(&validation).contains("MIR and native exit agree: 42"));
}

#[test]
fn missing_ambiguous_and_duplicate_module_layouts_fail() {
    let dir = tempfile::tempdir().unwrap();
    let root = write(
        dir.path(),
        "main.rb",
        "mod item; fn main() -> i64 { return 0; }",
    );
    expect_error(&root, "missing module file");
    write(
        dir.path(),
        "item.rb",
        "fn private_item() -> i64 { return 0; }",
    );
    write(
        dir.path(),
        "item/mod.rb",
        "fn unused_item() -> i64 { return 0; }",
    );
    expect_error(&root, "ambiguous module");
    fs::remove_dir_all(dir.path().join("item")).unwrap();
    write(dir.path(), "item", "an unrelated build output");
    let valid = verify(&root);
    assert!(valid.status.success(), "{}", text(&valid));
    fs::write(&root, "mod item; mod item; fn main() -> i64 { return 0; }").unwrap();
    expect_error(&root, "duplicate module");
}

#[test]
fn source_and_mir_errors_identify_actual_child_file() {
    let dir = tempfile::tempdir().unwrap();
    let root = write(
        dir.path(),
        "main.rb",
        "mod child; fn main() -> i64 { return 0; }",
    );
    let child = write(dir.path(), "child.rb", "// first line\n@");
    let json = expect_error(&root, "\"stage\":\"syntax\"");
    assert!(
        json.contains(
            "child.rb\",\"location\":{\"start_byte\":14,\"end_byte\":15,\"line\":2,\"column\":1}"
        ),
        "{json}"
    );
    let human = rable().arg("verify").arg(&root).output().unwrap();
    assert!(
        text(&human).contains("child.rb:2:1: syntax"),
        "{}",
        text(&human)
    );
    fs::write(&child, "// first line\nfn bad() -> i64 { return false; }").unwrap();
    let json = expect_error(&root, "\"status\":\"error\"");
    assert!(json.contains("child.rb\",\"location\":"), "{json}");
    assert!(json.contains("\"line\":2"), "{json}");
}

#[test]
fn module_privacy_unknown_import_and_invalid_unused_module() {
    let dir = tempfile::tempdir().unwrap();
    let root = write(
        dir.path(),
        "main.rb",
        "mod child; use crate::child::hidden; fn main() -> i64 { return 0; }",
    );
    write(dir.path(), "child.rb", "fn hidden() -> i64 { return 0; }");
    expect_error(&root, "hidden");
    fs::write(
        &root,
        "mod child; use crate::child::missing; fn main() -> i64 { return 0; }",
    )
    .unwrap();
    expect_error(&root, "missing");
    fs::write(&root, "mod child; fn main() -> i64 { return 0; }").unwrap();
    write(
        dir.path(),
        "child.rb",
        "fn bad() -> i64 ensures { result == 1 } { return 0; }",
    );
    let o = verify(&root);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(text(&o).contains("\"status\":\"refuted\""), "{}", text(&o));
    let destination = dir.path().join("not-generated");
    let build = rable()
        .arg("build")
        .arg(root)
        .arg("-o")
        .arg(&destination)
        .output()
        .unwrap();
    assert_eq!(build.status.code(), Some(1));
    assert!(!destination.exists());
}

#[cfg(unix)]
#[test]
fn canonical_aliases_and_symlink_escape_are_rejected() {
    use std::os::unix::fs::symlink;
    let dir = tempfile::tempdir().unwrap();
    let external = tempfile::tempdir().unwrap();
    let root = write(
        dir.path(),
        "main.rb",
        "mod item; fn main() -> i64 { return 0; }",
    );
    let outside = write(external.path(), "outside.rb", "@");
    let item = dir.path().join("item.rb");
    symlink(outside, &item).unwrap();
    let json = expect_error(&root, "escapes project root");
    assert!(!json.contains("\"stage\":\"syntax\""), "{json}");
    fs::remove_file(&item).unwrap();
    symlink(&root, &item).unwrap();
    expect_error(&root, "duplicate canonical source file");
    fs::remove_file(&item).unwrap();
    symlink(&item, &item).unwrap();
    expect_error(&root, "cannot resolve source file");
    fs::remove_file(&item).unwrap();
    symlink(external.path(), dir.path().join("item")).unwrap();
    expect_error(&root, "module directory escapes project root");
}

#[test]
fn source_budget_is_project_wide() {
    let dir = tempfile::tempdir().unwrap();
    let root = write(
        dir.path(),
        "main.rb",
        "mod child; fn main() -> i64 { return 0; }",
    );
    // Sparse regular file: the project cap rejects it before parsing or allocation.
    let child = fs::File::create(dir.path().join("child.rb")).unwrap();
    child.set_len(8 * 1024 * 1024).unwrap();
    expect_error(&root, "project source exceeds");
}

#[test]
fn root_entry_cannot_be_supplied_by_child() {
    let dir = tempfile::tempdir().unwrap();
    let root = write(dir.path(), "main.rb", "mod child;");
    write(
        dir.path(),
        "child.rb",
        "#[verified] #[total] pub fn main() -> i64 { return 42; }",
    );
    let out = dir.path().join("not-generated");
    let build = rable()
        .arg("build")
        .arg(root)
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(!build.status.success(), "{}", text(&build));
    assert!(!out.exists());
}

#[test]
fn depth_and_file_limits_fail_before_verification() {
    let dir = tempfile::tempdir().unwrap();
    let root = write(dir.path(), "main.rb", "mod m;");
    let mut prefix = PathBuf::new();
    for _ in 0..33 {
        write(dir.path(), prefix.join("m.rb").to_str().unwrap(), "mod m;");
        prefix.push("m");
    }
    expect_error(&root, "module nesting exceeds 32");

    let dir = tempfile::tempdir().unwrap();
    let mut declarations = String::new();
    for i in 0..256 {
        let name = format!("m{i}");
        declarations.push_str(&format!("mod {name};\n"));
        write(
            dir.path(),
            &format!("{name}.rb"),
            "fn local() -> i64 { return 0; }",
        );
    }
    let root = write(dir.path(), "main.rb", &declarations);
    expect_error(&root, "project has more than 256 source files");
}

#[test]
fn invalid_child_utf8_is_a_source_error() {
    let dir = tempfile::tempdir().unwrap();
    let root = write(dir.path(), "main.rb", "mod child;");
    fs::write(dir.path().join("child.rb"), [0xff]).unwrap();
    let json = expect_error(&root, "source is not UTF-8");
    assert!(json.contains("child.rb"), "{json}");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn object_and_linear_commands_share_the_module_loader() {
    let dir = tempfile::tempdir().unwrap();
    let root = write(
        dir.path(),
        "boot.rb",
        "mod child; use crate::child::value; #[verified] #[total] fn boot() -> i64 ensures { result == 42 } { return value(); }",
    );
    let child = write(
        dir.path(),
        "child.rb",
        "#[verified] #[total] pub fn value() -> i64 ensures { result == 42 } { return 42; }",
    );
    let object = dir.path().join("boot.o");
    let built = rable()
        .arg("build-object")
        .arg(&root)
        .args(["--entry", "boot", "-o"])
        .arg(&object)
        .output()
        .unwrap();
    assert!(built.status.success(), "{}", text(&built));
    assert_eq!(&fs::read(object).unwrap()[..6], b"\x7fELF\x02\x01");
    let cert = rable().arg("certify-linear").arg(&root).output().unwrap();
    assert!(cert.status.success(), "{}", text(&cert));
    fs::remove_file(child).unwrap();
    let forbidden = dir.path().join("forbidden.o");
    let blocked = rable()
        .arg("build-linear-object")
        .arg(&root)
        .args(["--entry", "boot", "-o"])
        .arg(&forbidden)
        .output()
        .unwrap();
    assert_eq!(blocked.status.code(), Some(1), "{}", text(&blocked));
    assert!(
        text(&blocked).contains("missing module file"),
        "{}",
        text(&blocked)
    );
    assert!(!forbidden.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn child_local_methods_still_verify_and_execute_through_ordinary_modules() {
    let temp = tempfile::tempdir().unwrap();
    let root = write(
        temp.path(),
        "main.rb",
        "mod child; use crate::child::read; #[verified] fn main()->i64 ensures{result==12}{return read();}",
    );
    write(
        temp.path(),
        "child.rb",
        "struct A{n:i64} impl A{#[total] fn get(self:A)->i64 ensures{result==old(self).n}{return self.n;}} #[total] pub fn read()->i64 ensures{result==12}{let a:A=new A{n:12};return a.get();}",
    );
    let result = rable().arg("validate").arg(&root).output().unwrap();
    assert!(result.status.success(), "{}", text(&result));
    assert!(
        text(&result).contains("0x000000000000000c"),
        "{}",
        text(&result)
    );
    assert!(
        text(&result).contains("MIR and native exit agree: 12"),
        "{}",
        text(&result)
    );
}

#[test]
fn invalid_unused_child_method_never_produces_an_ordinary_program() {
    let temp = tempfile::tempdir().unwrap();
    let root = write(
        temp.path(),
        "main.rb",
        "mod child; use crate::child::read; fn main()->i64{return read();}",
    );
    write(
        temp.path(),
        "child.rb",
        "struct A{n:i64} impl A{fn unused(self:A)->i64{return self.n;}} #[total] pub fn read()->i64{return 12;}",
    );
    let report = expect_error(&root, "method must be effect-free and #[total]");
    assert!(report.contains("child.rb"), "{report}");
    let output = temp.path().join("denied");
    let build = rable()
        .arg("build")
        .arg(&root)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert!(!build.status.success());
    assert!(!output.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn public_copy_methods_on_same_named_records_validate_across_modules() {
    let root =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/modules/value_methods/main.rb");
    let result = rable().arg("validate").arg(&root).output().unwrap();
    assert!(result.status.success(), "{}", text(&result));
    assert!(
        text(&result).contains("0x000000000000000c"),
        "{}",
        text(&result)
    );
    assert!(
        text(&result).contains("MIR and native exit agree: 12"),
        "{}",
        text(&result)
    );
}

#[test]
fn public_method_contract_failure_and_precondition_reject_without_elf() {
    let temp = tempfile::tempdir().unwrap();
    let root = write(
        temp.path(),
        "main.rb",
        "mod child; use crate::child::Point; fn main()->i64{let p:Point=new Point{x:12};return p.get();}",
    );
    let out = temp.path().join("denied");
    for (method, obligation) in [
        (
            "#[total] pub fn get(self:Point)->i64 ensures{result==0}{return self.x;}",
            "ensures[1]",
        ),
        (
            "#[total] pub fn get(self:Point)->i64 requires{self.x<0} ensures{result==old(self).x}{return self.x;}",
            "requires[1]",
        ),
    ] {
        write(
            temp.path(),
            "child.rb",
            &format!("pub struct Point{{x:i64}} impl Point{{{method}}}"),
        );
        let result = verify(&root);
        let report = text(&result);
        assert_eq!(result.status.code(), Some(1), "{report}");
        assert!(
            report.contains("\"status\":\"refuted\",\"admitted\":false"),
            "{report}"
        );
        let local = "__rable_value_method_5_Point_3_get";
        let symbol = format!("__rable_module_5_child_{}_{local}", local.len());
        let finding = if obligation == "ensures[1]" {
            format!(
                "\"function\":\"{symbol}\",\"obligation\":\"ensures[1] at bb0\",\"status\":\"refuted\""
            )
        } else {
            format!(
                "\"function\":\"main\",\"obligation\":\"bb0:3 call {symbol} requires[1]\",\"status\":\"refuted\""
            )
        };
        assert!(report.contains(&finding), "{report}");
        let build = rable()
            .arg("build")
            .arg(&root)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!build.status.success());
        assert!(!out.exists());
    }
}

#[test]
fn private_method_remains_inaccessible_and_profile_parser_stays_local() {
    let temp = tempfile::tempdir().unwrap();
    let root = write(
        temp.path(),
        "main.rb",
        "pub struct Point{x:i64} impl Point{#[total] fn get(self:Point)->i64{return self.x;}} mod caller; fn main()->i64{return 0;}",
    );
    write(
        temp.path(),
        "caller.rb",
        "use crate::Point as P; #[total] pub fn read(p:P)->i64{return p.get();}",
    );
    let report = expect_error(&root, "is private");
    assert!(report.contains("caller.rb"), "{report}");
    let source = write(
        temp.path(),
        "public_method.rb",
        "pub struct Point{x:i64} impl Point{#[total] pub fn get(self:Point)->i64{return self.x;}} fn main()->i64{return 0;}",
    );
    let proof = rable()
        .arg("verify-sequence")
        .arg(&source)
        .output()
        .unwrap();
    assert!(!proof.status.success());
    assert!(
        text(&proof).contains("public methods require ordinary project resolution"),
        "{}",
        text(&proof)
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn imported_generic_array_method_validates_copy_snapshot_full_width() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/modules/generic_methods/main.rb");
    let result = rable().arg("validate").arg(root).output().unwrap();
    assert!(result.status.success(), "{}", text(&result));
    assert!(
        text(&result).contains("0x000000000000012a"),
        "{}",
        text(&result)
    );
    assert!(
        text(&result).contains("MIR and native exit agree: 42"),
        "{}",
        text(&result)
    );
}

#[test]
fn each_generic_method_instance_retains_ordinary_proof_obligations() {
    let dir = tempfile::tempdir().unwrap();
    let src = "struct Box<T>{n:T} impl<T> Box<T>{#[total] fn succ(self:Box<T>)->T requires{self.n<=255} ensures{result>old(self).n}{return self.n+1;}}";
    let main = |t: &str, v: &str| {
        format!("{src} fn main()->{t}{{let b:Box<{t}>=new Box<{t}>{{n:{v}}};return b.succ();}}")
    };
    let path = write(dir.path(), "main.rb", &main("u16", "255"));
    let ok = verify(&path);
    assert!(ok.status.success(), "{}", text(&ok));
    let out = dir.path().join("not-admitted");
    for (source, reason) in [
        (
            format!(
                "{src} fn main()->u8{{let good:Box<u16>=new Box<u16>{{n:255}};let ignored:u16=good.succ();let bad:Box<u8>=new Box<u8>{{n:255}};return bad.succ();}}"
            ),
            "Overflow check #0",
        ),
        (main("u16", "256"), "requires[1]"),
        (
            main("u16", "255").replace("result>old(self).n", "result==old(self).n"),
            "ensures[1] at bb0",
        ),
    ] {
        fs::write(&path, source).unwrap();
        let res = verify(&path);
        let report = text(&res);
        assert_eq!(res.status.code(), Some(1), "{report}");
        assert!(
            report.contains("\"status\":\"refuted\",\"admitted\":false"),
            "{report}"
        );
        assert!(
            report.contains(&format!("{reason}\",\"status\":\"refuted\"")),
            "{report}"
        );
        if reason.starts_with("Overflow") {
            assert!(
                report.contains("\"name\":\"self.n\",\"value\":\"255\""),
                "{report}"
            );
        }
        let denied = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!denied.status.success() && !out.exists());
    }
}

#[test]
fn unsupported_generic_method_argument_does_not_emit_an_executable() {
    let dir = tempfile::tempdir().unwrap();
    let path = write(
        dir.path(),
        "main.rb",
        "struct Tag<T>{n:u8} impl<T> Tag<T>{#[total] fn value(self:Tag<T>)->u8{return self.n;}} fn main()->u8{let t:Tag<[u16;2]>=new Tag<[u16;2]>{n:3};return t.value();}",
    );
    expect_error(&path, "explicit scalar and const arguments");
    let out = dir.path().join("not-admitted");
    let build = rable()
        .arg("build")
        .arg(path)
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(!build.status.success());
    assert!(!out.exists());
}

#[test]
fn parametric_method_calls_enforce_concrete_receiver_and_contracts() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("not-admitted");
    let base = "struct Phantom<T>{n:u8} impl<T> Phantom<T>{#[total] fn value(self:Phantom<T>)->u8{return self.n;}} #[total] fn forward<U>(x:Phantom<U>)->u8{return x.value();}";
    let path = write(
        dir.path(),
        "main.rb",
        &format!(
            "{base} fn main()->u8{{let x:Phantom<[u8;2]>=new Phantom<[u8;2]>{{n:42}};return forward::<[u8;2]>(x);}}"
        ),
    );
    expect_error(
        &path,
        "generic method specialization requires scalar type arguments",
    );
    let denied = rable()
        .arg("build")
        .arg(&path)
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(!denied.status.success() && !out.exists());

    let source = "struct Buf<T>{n:T} impl<U> Buf<U>{#[total] fn next(self:Buf<U>)->U requires{self.n<=255} ensures{result>old(self).n}{return self.n+1;}} #[total] fn advance<V>(b:Buf<V>)->V requires{b.n<=255} ensures{result>old(b).n}{return b.next();}";
    let client = |t: &str, n: u64| {
        format!(
            "{source} fn main()->{t}{{let b:Buf<{t}>=new Buf<{t}>{{n:{n}}};return advance::<{t}>(b);}}"
        )
    };
    fs::write(&path, client("u16", 255)).unwrap();
    let result = verify(&path);
    assert!(result.status.success(), "{}", text(&result));
    for (program, reason) in [
        (client("u8", 255), "Overflow check #0"),
        (client("u16", 256), "requires[1]"),
        (
            client("u16", 255).replace("result>old(self).n", "result==old(self).n"),
            "ensures[1] at bb0",
        ),
    ] {
        fs::write(&path, program).unwrap();
        let result = verify(&path);
        let report = text(&result);
        assert_eq!(result.status.code(), Some(1), "{report}");
        assert!(
            report.contains("\"status\":\"refuted\",\"admitted\":false"),
            "{report}"
        );
        assert!(
            report.contains(&format!("{reason}\",\"status\":\"refuted\"")),
            "{report}"
        );
        let denied = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!denied.status.success() && !out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn static_traits_validate_concrete_scalar_and_copy_record_calls() {
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/modules/static_traits/main.rb");
    let result = rable().arg("validate").arg(&source).output().unwrap();
    assert!(result.status.success(), "{}", text(&result));
    assert!(
        text(&result).contains("0x000000000000012a"),
        "{}",
        text(&result)
    );
    assert!(
        text(&result).contains("MIR and native exit agree: 42"),
        "{}",
        text(&result)
    );
}

#[test]
fn static_traits_use_only_actual_implementation_contracts() {
    let dir = tempfile::tempdir().unwrap();
    let interface = "trait T{fn f(self:Self)->u64;} impl T for u64{#[total] fn f(self:u64)->u64 ensures{result==old(self)}{return self;}}";
    let good = format!("{interface} fn main()->u64{{return <u64 as T>::f(42);}}");
    let path = write(dir.path(), "main.rb", &good);
    assert!(verify(&path).status.success());
    let out = dir.path().join("not-admitted");
    let case1 = good.replace("result==old(self)", "result==0");
    let case2 = good.replace(
        "ensures{result==old(self)}",
        "requires{self<10} ensures{result==old(self)}",
    );
    let case3 = format!(
        "{interface} impl T for u8{{#[total] fn f(self:u8)->u64 ensures{{result==0}}{{return 1;}}}} fn main()->u64{{return <u64 as T>::f(42);}}"
    );
    for (source, reason) in [
        (case1, "ensures[1] at bb0"),
        (case2, "requires[1]"),
        (case3, "ensures[1] at bb0"),
    ] {
        fs::write(&path, source).unwrap();
        let report = text(&verify(&path));
        assert!(
            report.contains("\"status\":\"refuted\",\"admitted\":false"),
            "{report}"
        );
        assert!(
            report.contains(&format!("{reason}\",\"status\":\"refuted\"")),
            "{report}"
        );
        let denied = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!denied.status.success() && !out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn explicit_trait_bounds_validate_scalar_bool_and_record_specializations() {
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/modules/trait_bounds/main.rb");
    let result = rable().arg("validate").arg(&source).output().unwrap();
    assert!(result.status.success(), "{}", text(&result));
    assert!(
        text(&result).contains("0x000000000000012a"),
        "{}",
        text(&result)
    );
    assert!(
        text(&result).contains("MIR and native exit agree: 42"),
        "{}",
        text(&result)
    );
}

#[test]
fn bounded_generic_calls_use_concrete_contracts_not_abstract_axioms() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("not-admitted");
    let interface = "trait T{fn f(self:Self)->u64;} impl T for u64{#[total] fn f(self:u64)->u64 requires{self<10} ensures{result==old(self)}{return self;}}";
    let wrapper = "#[total] fn wrap<X:T>(x:X)->u64 requires{x<10} ensures{result==old(x)}{return <X as T>::f(x);}";
    let good = format!("{interface} {wrapper} fn main()->u64{{return wrap::<u64>(7);}}");
    let path = write(dir.path(), "main.rb", &good);
    assert!(verify(&path).status.success());
    for (source, reason) in [
        (
            good.replace("requires{x<10}", "requires{x<20}"),
            "requires[1]",
        ),
        (
            good.replace("wrap::<u64>(7)", "wrap::<u64>(42)"),
            "requires[1]",
        ),
        (
            good.replace("result==old(self)", "result==0"),
            "ensures[1] at bb0",
        ),
        (
            good.replace("result==old(x)", "result==0"),
            "ensures[1] at bb0",
        ),
    ] {
        fs::write(&path, source).unwrap();
        let report = text(&verify(&path));
        assert!(
            report.contains("\"status\":\"refuted\",\"admitted\":false"),
            "{report}"
        );
        assert!(
            report.contains(&format!("{reason}\",\"status\":\"refuted\"")),
            "{report}"
        );
        let denied = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!denied.status.success() && !out.exists());
    }
    fs::write(&path, good.replace("wrap::<u64>(7)", "wrap::<u8>(7)")).unwrap();
    expect_error(&path, "does not implement required trait bound");
    let denied = rable()
        .arg("build")
        .arg(&path)
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(!denied.status.success() && !out.exists());
}

#[test]
fn unused_bound_template_accepts_empty_impl_catalog_but_not_bad_selection() {
    let dir = tempfile::tempdir().unwrap();
    let source = "trait T{fn f(self:Self)->u64;} #[total] fn unused<X:T>(x:X)->u64{return <X as T>::f(x);} fn main()->u64{return 0;}";
    let path = write(dir.path(), "main.rb", source);
    let output = verify(&path);
    assert!(output.status.success(), "{}", text(&output));
    assert!(!text(&output).contains("mono_fn"), "{}", text(&output));
    fs::write(&path, source.replace("::f(x)", "::missing(x)")).unwrap();
    expect_error(&path, "unknown trait member");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn bounded_methods_check_concrete_contracts_and_execute_imported_specializations() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/modules/bounded_methods/main.rb");
    let run = rable().arg("validate").arg(&source).output().unwrap();
    let report = text(&run);
    assert!(run.status.success(), "{report}");
    assert!(
        report.contains("0x000000000000012a") && report.contains("MIR and native exit agree: 42"),
        "{report}"
    );
}

#[test]
fn false_bounded_method_and_actual_trait_impl_contracts_do_not_produce_an_elf() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.rb");
    let out = dir.path().join("not-admitted");
    let src = "trait Rate{fn rate(self:Self)->u64;} impl Rate for u64{#[total] fn rate(self:u64)->u64 requires{self<10} ensures{result==old(self)}{return self;}} struct Box<T>{n:T} impl<X:Rate> Box<X>{#[total] fn get(self:Box<X>)->u64 requires{self.n<10} ensures{result==old(self).n}{return <X as Rate>::rate(self.n);}} fn main()->u64{let b:Box<u64>=new Box<u64>{n:7};return b.get();}";
    fs::write(&path, src).unwrap();
    let good = verify(&path);
    assert!(good.status.success(), "{}", text(&good));
    for (from, to, reason) in [
        ("self.n<10", "self.n<20", "requires[1]"),
        ("{n:7}", "{n:11}", "requires[1]"),
        ("result==old(self).n", "result==0", "ensures[1]"),
        ("result==old(self)}", "result==0}", "ensures[1]"),
    ] {
        fs::write(&path, src.replace(from, to)).unwrap();
        let report = text(&verify(&path));
        assert!(
            report.contains("\"status\":\"refuted\",\"admitted\":false") && report.contains(reason),
            "{report}"
        );
        let denied = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!denied.status.success() && !out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn method_local_generic_arguments_validate_native_and_model() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/modules/method_local_generics/main.rb");
    let run = rable().arg("validate").arg(&path).output().unwrap();
    let report = text(&run);
    assert!(run.status.success(), "{report}");
    assert!(
        report.contains("0x000000000000012a") && report.contains("MIR and native exit agree: 42"),
        "{report}"
    );
}

#[test]
fn each_method_local_specialization_retains_its_contract() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.rb");
    let out = dir.path().join("not-admitted");
    let good = "struct Tag{n:u64} impl Tag{#[total] fn add<T>(self:Tag,x:T)->T requires{x<255} ensures{result==old(x)+1}{return x+1;}} fn main()->u16{let t:Tag=new Tag{n:0};return t.add::<u16>(254);}";
    fs::write(&path, good).unwrap();
    let output = verify(&path);
    assert!(output.status.success(), "{}", text(&output));
    for (source, reason) in [
        (good.replace("::<u16>(254)", "::<u16>(255)"), "requires[1]"),
        (good.replace("old(x)+1", "old(x)"), "ensures[1]"),
    ] {
        fs::write(&path, &source).unwrap();
        let report = text(&verify(&path));
        assert!(
            report.contains("\"status\":\"refuted\",\"admitted\":false") && report.contains(reason),
            "{report}"
        );
        let denied = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!denied.status.success() && !out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn enum_methods_validate_option_result_across_variants() {
    let file =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library/outcome_methods_example.rb");
    let validation = rable().arg("validate").arg(file).output().unwrap();
    let report = text(&validation);
    assert!(validation.status.success(), "{report}");
    assert!(
        report.contains("0x000000000000012a") && report.contains("MIR and native exit agree: 42"),
        "{report}"
    );
}

#[test]
fn enum_methods_reject_false_concrete_contract_without_emitting_elf() {
    let temp = tempfile::tempdir().unwrap();
    let src = "enum Maybe<T>{None,Some(T)}
        impl<T> Maybe<T>{#[total] fn has(self:Maybe<T>)->bool
            ensures{result==is_variant(old(self),Maybe::<T>::Some)}
            {return is_variant(self,Maybe::<T>::Some);}}
        fn main()->bool{let yes:Maybe<bool>=Maybe::<bool>::Some(false);return yes.has();}";
    let file = write(temp.path(), "main.rb", src);
    let ok = verify(&file);
    assert!(ok.status.success(), "{}", text(&ok));
    for (invalid, reason) in [
        (
            src.replace("ensures{result==", "ensures{result!="),
            "ensures[1]",
        ),
        // An unguarded projection is not legal for an arbitrary Maybe<bool>,
        // even though this particular caller happens to pass Some(false).
        (
            src.replace(
                "return is_variant(self,Maybe::<T>::Some);",
                "return payload(self,Maybe::<T>::Some,0);",
            ),
            r#"{"name":"self","value":"None"}"#,
        ),
    ] {
        fs::write(&file, invalid).unwrap();
        let diag = text(&verify(&file));
        assert!(
            diag.contains("\"status\":\"refuted\",\"admitted\":false") && diag.contains(reason),
            "{diag}"
        );
        let out = temp.path().join("denied");
        let denied = rable()
            .arg("build")
            .arg(&file)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!denied.status.success() && !out.exists());
    }
}

#[test]
fn enum_conversion_rejects_an_incorrect_error_payload_before_emission() {
    let dir = tempfile::tempdir().unwrap();
    let module = include_str!("../../../library/outcome.rb");
    let wrong = module.replace(
        "payload(result, Result::<T, E>::Err, 0) == old(error)",
        "payload(result, Result::<T, E>::Err, 0) != old(error)",
    );
    assert_ne!(module, wrong);
    write(dir.path(), "outcome.rb", &wrong);
    let path = write(
        dir.path(),
        "main.rb",
        "mod outcome; use crate::outcome::Option; use crate::outcome::Result; fn main()->bool{let v:Option<u64>=Option::<u64>::None;let e:Result<u64,bool>=v.ok_or::<bool>(true);return is_variant(e,Result::<u64,bool>::Err);}",
    );
    let diag = text(&verify(&path));
    assert!(
        diag.contains(r#""status":"refuted","admitted":false"#) && diag.contains("ensures[3]"),
        "{diag}"
    );
    let out = dir.path().join("denied");
    let denied = rable()
        .arg("build")
        .arg(path)
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(!denied.status.success() && !out.exists());
}
