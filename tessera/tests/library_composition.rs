use tessera::kernel::{KernelError, Limits, check_closed};
use tessera::surface::{check_module, check_module_with_libraries};

const GENERIC: &str = include_str!("../examples/generic_equality.rmodule");
const CLIENT: &str = include_str!("../examples/classification_client.rmodule");
const SIMPLE: &str = "(module lib (def n nat (succ zero)))";

fn limits() -> Limits {
    Limits {
        steps: 1_000_000,
        ..Limits::default()
    }
}

fn invalid(client: &str, libs: &[&str], message: &str) {
    let result = check_module_with_libraries(client, libs, limits());
    assert!(
        matches!(&result, Err(KernelError::Invalid(msg)) if msg.contains(message)),
        "{result:?}"
    );
}

#[test]
fn classification_client_reuses_closed_theorem_without_copying_source() {
    let checked = check_module_with_libraries(CLIENT, &[GENERIC], limits()).unwrap();
    assert_eq!(checked.name, "classificationClient");
    assert_eq!(checked.declarations.len(), 1);
    let proof = &checked.declarations[0];
    assert!(proof.theorem);
    assert_eq!(proof.name, "keepCertificate");
    check_closed(&proof.value, &proof.ty, limits()).unwrap();
    let original = check_module(GENERIC, limits()).unwrap();
    let lemma = original
        .declarations
        .iter()
        .find(|d| d.name == "retainClassification")
        .unwrap();
    assert_eq!(proof.value, lemma.value);
    assert_eq!(proof.ty, lemma.ty);
}

#[test]
fn selection_is_explicit_and_local_binders_still_shadow_aliases() {
    let client = "(module client (use lib n size)
        (def identity (pi size nat nat) (lam size nat size))
        (theorem selected (eq nat size (succ zero)) (refl nat (succ zero)))
        (theorem shadowed (eq nat (app identity zero) zero) (refl nat zero)))";
    let checked = check_module_with_libraries(client, &[SIMPLE], limits()).unwrap();
    assert_eq!(checked.declarations.len(), 3);
    for declaration in checked.declarations {
        check_closed(&declaration.value, &declaration.ty, limits()).unwrap();
    }
    invalid("(module client (def x nat n))", &[SIMPLE], "unknown name");
    invalid(
        "(module client (use lib nonexistent n) (def x nat zero))",
        &[SIMPLE],
        "unknown declaration",
    );
    invalid(
        "(module client (use missing n n) (def x nat n))",
        &[SIMPLE],
        "unknown library",
    );
    assert!(check_module(client, limits()).is_err());
}

#[test]
fn duplicate_names_and_late_imports_never_overwrite_an_environment() {
    for client in [
        "(module client (use lib n x) (use lib n x) (def y nat x))",
        "(module client (use lib n x) (def x nat zero))",
    ] {
        invalid(client, &[SIMPLE], "duplicate declaration x");
    }
    invalid(
        "(module client (def x nat zero) (use lib n a))",
        &[SIMPLE],
        "must precede",
    );
    invalid(
        "(module client (use lib n a))",
        &[SIMPLE],
        "at least one declaration",
    );
    invalid(
        "(module client (def x nat zero))",
        &[SIMPLE, SIMPLE],
        "duplicate library module",
    );
    invalid(
        "(module lib (def x nat zero))",
        &[SIMPLE],
        "client duplicates library",
    );
}

#[test]
fn no_invalid_or_unchecked_library_even_when_unused() {
    let client = "(module client (def x nat zero))";
    let invalid_lib = "(module bad (def a nat zero)
        (theorem wrong (eq nat zero (succ zero)) (refl nat zero)))";
    invalid(client, &[invalid_lib], "declaration wrong (kernel check)");
    let dependent_lib = "(module second (use lib n n) (def x nat n))";
    invalid(client, &[dependent_lib], "unknown library module lib");
    invalid(
        "(module client (use lib n n)
           (theorem wrong (eq nat n zero) (refl nat zero)))",
        &[SIMPLE],
        "declaration wrong (kernel check)",
    );
    invalid(
        "(module client (use ../../bad n n) (def x nat n))",
        &[SIMPLE],
        "ASCII identifier/decimal atom",
    );
}

#[test]
fn aggregate_budgets_are_fail_closed() {
    let client = "(module client (use lib n n) (def x nat n))";
    for constrained in [
        Limits {
            steps: 100,
            ..limits()
        },
        Limits {
            max_nodes: 10,
            ..limits()
        },
    ] {
        assert!(matches!(
            check_module_with_libraries(client, &[SIMPLE], constrained),
            Err(KernelError::ResourceLimit(_))
        ));
    }
    let many = [SIMPLE; 17];
    assert!(matches!(
        check_module_with_libraries(client, &many, limits()),
        Err(KernelError::ResourceLimit(msg)) if msg.contains("library limit")
    ));
    let huge = " ".repeat(8 * 1024 * 1024);
    assert!(matches!(
        check_module_with_libraries(client, &[&huge], limits()),
        Err(KernelError::ResourceLimit(msg)) if msg.contains("combined source byte")
    ));
}

#[test]
fn import_copies_charge_client_expansion_before_exposure() {
    // All modules individually parse below 65 nodes. The library stores a
    // value of 13 nodes, and the client's six aliases require 78 nodes.
    // The client's own declaration is tiny; it must not be enough to evade
    // the aggregate bound.
    let library = format!(
        "(module lib (def n nat {}zero{}))",
        "(succ ".repeat(12),
        ")".repeat(12)
    );
    let client = "(module client
        (use lib n a) (use lib n b) (use lib n c)
        (use lib n d) (use lib n e) (use lib n f)
        (def result nat zero))";
    assert!(check_module_with_libraries(client, &[&library], limits()).is_ok());
    let constrained = Limits {
        max_nodes: 130,
        ..limits()
    };
    assert!(matches!(
        check_module_with_libraries(client, &[&library], constrained),
        Err(KernelError::ResourceLimit(msg)) if msg.contains("declaration f (library import)")
    ));
}

#[test]
fn same_export_names_from_distinct_modules_are_selected_deterministically() {
    let second = "(module other (def n nat zero))";
    let client = "(module client (use lib n one) (use other n nil)
        (theorem first (eq nat one (succ zero)) (refl nat (succ zero)))
        (theorem second (eq nat nil zero) (refl nat zero)))";
    let a = check_module_with_libraries(client, &[SIMPLE, second], limits()).unwrap();
    let b = check_module_with_libraries(client, &[second, SIMPLE], limits()).unwrap();
    assert_eq!(a, b);
    invalid(
        "(module client (use lib n one) (def x nat n))",
        &[SIMPLE, second],
        "unknown name",
    );
}

#[test]
fn explicit_transitive_composition_is_order_independent_and_closed() {
    let source = include_str!("../examples/classification_transitive_client.rmodule");
    let a = check_module_with_libraries(source, &[CLIENT, GENERIC], limits()).unwrap();
    let b = check_module_with_libraries(source, &[GENERIC, CLIENT], limits()).unwrap();
    assert_eq!(a, b);
    assert_eq!(a.name, "classificationReport");
    let proof = &a.declarations[0];
    check_closed(&proof.value, &proof.ty, limits()).unwrap();
    invalid(source, &[CLIENT], "unknown library module genericEquality");
    // The imported name is not itself exported from the middle library.
    let alias = "(module aliasClient (use classificationClient retain retain)
        (def x nat zero))";
    invalid(alias, &[CLIENT, GENERIC], "unknown declaration retain");
    let invisible = "(module invisible (use classificationClient keepCertificate cert)
        (def bad nat retainClassification))";
    invalid(invisible, &[CLIENT, GENERIC], "unknown name");
}

#[test]
fn diamond_dependencies_and_cycle_diagnostics() {
    let left = "(module left (use lib n base) (def n nat base))";
    let right = "(module right (use lib n base) (def n nat base))";
    let client = "(module client (use left n l) (use right n r)
        (theorem agreement (eq nat l r) (refl nat (succ zero))))";
    let a = check_module_with_libraries(client, &[right, left, SIMPLE], limits()).unwrap();
    let b = check_module_with_libraries(client, &[SIMPLE, left, right], limits()).unwrap();
    assert_eq!(a, b);

    let self_cycle = "(module self (use self n x) (def n nat x))";
    invalid(
        "(module client (def x nat zero))",
        &[self_cycle],
        "cyclic library dependencies",
    );
    let first = "(module first (use second n x) (def n nat x))";
    let second = "(module second (use first n x) (def n nat x))";
    let a = check_module_with_libraries(client, &[first, second, left, right, SIMPLE], limits());
    let b = check_module_with_libraries(client, &[SIMPLE, left, right, second, first], limits());
    assert_eq!(a, b);
    assert!(matches!(a, Err(KernelError::Invalid(msg)) if msg.contains("first, second")));
    let depends_on_client = "(module lib (use client x n) (def n nat zero))";
    invalid(
        "(module client (def x nat zero))",
        &[depends_on_client],
        "unknown library module client",
    );
}

#[test]
fn topological_check_rejects_bad_unused_modules_and_does_not_leak_names() {
    let bad_child = "(module child (use lib n n)
        (theorem wrong (eq nat n zero) (refl nat zero)))";
    invalid(
        "(module client (def x nat zero))",
        &[bad_child, SIMPLE],
        "declaration wrong (kernel check)",
    );
    let unrelated = "(module unrelated (def n nat n))";
    invalid(
        "(module client (def x nat zero))",
        &[unrelated, SIMPLE],
        "unknown name",
    );
    let later_bad = "(module zed (theorem late nat nat))";
    let earlier_bad = "(module alpha (theorem early nat nat))";
    for libs in [[later_bad, earlier_bad], [earlier_bad, later_bad]] {
        invalid(
            "(module client (def x nat zero))",
            &libs,
            "declaration early (kernel check)",
        );
    }
}

#[test]
fn a_chain_propagates_resource_exhaustion_not_a_partial_admission() {
    // All individually fit the parser allowance. The chain grows a closed
    // value until expansion accounting in a later module is exhausted.
    let base = "(module base (def n nat (succ zero)))";
    let middle = "(module middle (use base n n)
        (def x nat (succ (succ (succ n)))))";
    let top = "(module top (use middle x n) (def x nat (succ (succ (succ n)))))";
    let client = "(module client (use top x n) (def x nat (succ n)))";
    let libraries = [top, base, middle];
    assert!(check_module_with_libraries(client, &libraries, limits()).is_ok());
    let tight = Limits {
        max_nodes: 100,
        ..limits()
    };
    assert!(matches!(
        check_module_with_libraries(client, &libraries, tight),
        Err(KernelError::ResourceLimit(msg)) if msg.contains("declaration x")
    ));
}

#[test]
fn shared_suffix_cancels_but_cannot_disguise_a_missing_batch() {
    let counts = include_str!("../examples/batch_counts.rmodule");
    let constructors = include_str!("../examples/nat_constructors.rmodule");
    let balance = include_str!("../examples/batch_balance.rmodule");
    let client = include_str!("../examples/missing_batch.rmodule");
    let libraries = [balance, counts, constructors];
    let checked = check_module_with_libraries(client, &libraries, limits()).unwrap();
    let [proof] = checked.declarations.as_slice() else {
        panic!("expected exactly the missing-prefix theorem");
    };
    assert!(proof.theorem);
    assert_eq!(proof.name, "missingNonemptyPrefix");
    check_closed(&proof.value, &proof.ty, limits()).unwrap();

    // If both prefixes can be one, equal totals no longer imply a contradiction.
    let wrong = client.replace("(app add zero)", "(app add (succ zero))");
    assert_ne!(client, wrong);
    invalid(
        &wrong,
        &libraries,
        "declaration missingNonemptyPrefix (kernel check)",
    );
}
