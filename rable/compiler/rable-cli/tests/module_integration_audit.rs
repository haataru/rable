use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn write(root: &Path, relative: &str, source: &str) {
    let file = root.join(relative);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, source).unwrap();
}

fn run(root: &Path, command: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(command)
        .arg(root.join("main.rb"))
        .output()
        .unwrap()
}

fn report(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn imported_slice_and_exclusive_contracts_cross_nested_module_aliases() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "main.rb",
        r#"
mod buffer;
use crate::buffer::copy_view as copy;
fn main()->i64 ensures {result==42} {
    let data:[i64;4]=[0,19,23,0];
    let mut dst:[i64;2]=[0,0];
    copy(&data[1..3],&mut dst);
    return dst[0]+dst[1];
}
"#,
    );
    write(
        dir.path(),
        "buffer/mod.rb",
        r#"
mod internal;
use crate::buffer::internal::read_first as head;
#[total] pub fn copy_view(src:&[i64],dst:&mut [i64;2])
    requires {(*src).len()==2}
    ensures {(*dst)[0]==old(*src)[0]}
    ensures {(*dst)[1]==old(*src)[1]}
{
    (*dst)[0]=head(src,0);
    (*dst)[1]=head(src,1);
    return;
}
"#,
    );
    write(
        dir.path(),
        "buffer/internal.rb",
        r#"
#[total] pub fn read_first(r:&[i64],i:u64)->i64
    requires {i<(*r).len()}
    ensures {result==old(*r)[i]}
{
    return (*r)[i];
}
"#,
    );
    let result = run(dir.path(), "validate");
    let text = report(&result);
    assert!(result.status.success(), "{text}");
    assert!(text.contains("MIR and native exit agree: 42"), "{text}");
    assert!(
        text.contains("MIR and decoded ELF model agree on full return"),
        "{text}"
    );
}

#[test]
fn parent_import_alias_does_not_collide_with_child_generic_binder() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "main.rb",
        r#"mod child; pub struct T{value:i64}
use crate::child::select;
fn main()->i64 ensures {result==42} {
    let a:T = new T{value:1};
    return select::<i64>(a,42);
}
"#,
    );
    write(
        dir.path(),
        "child.rb",
        r#"use crate::T as Alias;
#[total] pub fn select<T>(x:Alias,y:T)->T ensures {result==old(y)} {return y;}
"#,
    );
    let result = run(dir.path(), "verify");
    assert!(result.status.success(), "{}", report(&result));
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let result = run(dir.path(), "validate");
        let text = report(&result);
        assert!(result.status.success(), "{text}");
        assert!(text.contains("MIR and native exit agree: 42"), "{text}");
        assert!(
            text.contains("MIR and decoded ELF model agree on full return"),
            "{text}"
        );
    }
}

#[test]
fn nested_child_utf8_diagnostic_offset_is_not_parent_or_sibling_offset() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "main.rb",
        "mod earlier; mod outer; fn main() {}",
    );
    write(dir.path(), "earlier.rb", "// preceding module\n");
    write(dir.path(), "outer.rb", "mod inner;");
    let source = "// 🌱 UTF-8 comment\nfn f()->i64 { return absent(); }";
    write(dir.path(), "outer/inner/mod.rb", source);
    let result = run(dir.path(), "verify");
    let text = report(&result);
    let start = source.find("absent").unwrap();
    let end = start + "absent()".len();
    assert_eq!(result.status.code(), Some(1), "{text}");
    assert!(text.contains("outer/inner/mod.rb:2:22: module"), "{text}");
    assert!(text.contains(&format!("bytes {start}..{end}")), "{text}");
}
