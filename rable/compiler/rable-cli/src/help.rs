//! Derive both help views from the same command descriptions.
macro_rules! commands {
    ($( $name:literal, $args:literal, $summary:literal; )+) => {
        pub const HELP: &str = concat!(
            "Usage: rable COMMAND [ARGUMENTS]\n",
            "       rable help COMMAND\n\n",
            $("  rable ", $name, " ", $args, "\n",)+
            "\n", $($name, "  ", $summary, "\n",)+
        );

        pub fn for_command(name: &std::ffi::OsStr) -> Option<&'static str> {
            match name.to_str()? {
                $( $name => Some(concat!("Usage: rable ", $name, " ", $args, "\n\n", $summary, "\n")), )+
                _ => None,
            }
        }
    };
}

commands! {
    "build-line-stdio", "FILE.rb -o OUTPUT", "Build one LF-framed line reader (16 stored bytes, at most 17 completed reads) with proved compact exit result and no stdout. Fixed finite decoder/native validation; Linux x86-64 only; never overwrites output.";
    "build-line-report", "FILE.rb -o OUTPUT", "Build one bounded line report (16 stored stdin bytes, at most 17 completed reads, at most 16 stdout bytes). Proved output extent and source status below 255; write failure returns 255. Finite decoder/native validation; Linux x86-64 only; never overwrites output.";
    "build-stream-report", "FILE.rb -o OUTPUT", "Build a proof-bound stdin/stdout stream (32 line attempts, 16 input/output bytes per line; process stop codes 0..6, source status is data). Finite decoder/native validation; Linux x86-64 only; never overwrites output.";
    "verify-stream-transition", "FILE.rb", "Prove closed Copy-state initialization, inductive transition and output extent; proof only, no executable admission.";
    "interpret-stream-transition", "FILE.rb HEX:eof|error|none WRITES [HEX:terminal WRITES ...]", "Interpret supplied bounded read/write replies only. WRITES is none or comma-separated pN,zero,error. Up to 32 lines; explicit inconclusive diagnostics, no host I/O or native admission.";
    "verify-line-output", "FILE.rb", "Prove the pure packed output record of a bounded line continuation; no actual stdout or executable admission.";
    "interpret-line-output", "FILE.rb HEX:eof|error|none [CASE ...]", "Interpret supplied line replies and return exact packed output bytes, extent and status as JSON; no host output.";
    "interpret-line-output-fields", "FILE.rb HEX:eof|error|none [CASE ...]", "Prove the exact pure scalar field selector and compare all four interpreted fields with the aggregate; no ABI, host writes or executable admission.";
    "verify-line-abi", "FILE.rb", "Prove the compiler-owned pure scalar ABI adaptation of the line continuation; no native I/O admission.";
    "interpret-line-stdio", "FILE.rb HEX:eof|error|none [CASE ...]", "Interpret supplied bounded line replies through the verified pure continuation; JSON reference results only, no host I/O or native admission.";
    "verify-line-stdio", "FILE.rb [--json]", "Check the pure continuation of one bounded modeled LF-framed read; proof only, no executable admission.";
    "verify-byte-stdio", "FILE.rb [--json]", "Check one typed pure byte call within scalar stdio; proof only, no executable admission.";
    "build-byte-stdio", "FILE.rb -o OUTPUT", "Build a bounded typed pure-byte stdio ELF only after complete decoded and controlled native validation. Linux x86-64 only; never overwrites output.";
    "verify", "FILE.rb [--json] [--emit-vcs OUTPUT.json]", "Parse, typecheck and verify every function. Unknown proofs fail.";
    "verify-resource", "FILE.rb [--json]", "Check compositional byte-owner contracts; proof only, not executable admission.";
    "verify-sequence", "FILE.rb [--json]", "Check the closed initialized-value sequence profile; proof only. No executable admission; unknown or outside-profile proofs fail.";
    "verify-sequence-module", "FILE.rb [--json]", "Proof only: replay every modeled reachable call from closed main. Uncalled functions receive static checks only.";
    "emit-mir", "FILE.rb -o OUTPUT.rmir", "Emit canonical typed MIR after source lowering (not proof admission).";
    "check-mir", "FILE.rb ARTIFACT.rmir [--json]", "Compare exact artifact bytes and typed values with fresh source; not a proof check.";
    "generate-portable", "FILE.rb -o OUTPUT.rprf", "Generate and independently replay complete supported linear proof evidence.";
    "check-portable", "FILE.rb ARTIFACT.rprf [--json]", "Independently replay actual source obligations and evidence; no solver.";
    "build-portable", "FILE.rb ARTIFACT.rprf -o OUTPUT", "Build from the independently replayed source admission; no solver fallback.";
    "build", "FILE.rb [--profile resource|typed-sequence|text|file-prefix|file-fold|file-report|scoped-loan|heap-map|heap-set] [-o OUTPUT]", "Write a verified Linux x86-64 ELF (default: FILE without .rb). Explicit profiles require -o OUTPUT: resource admits bounded standalone byte-owner graphs with exact finite model validation, without executing the generated ELF during compilation; typed-sequence admits bounded standalone Vector Copy-element graphs, including one-frame Pop or Replace, one-frame or composed mixed Pop/Replace (model-only publication), and closed fresh-owner and Take/return helpers; text admits bounded closed String/Vec<u8>/Vec<u16> graphs with bool/u8/u16/u64 Copy roles and checked distinct-owner String append, validated by complete finite decoded histories without executing the artifact during compilation; file-prefix admits a fixed input.txt read-only composition (0..16 bytes); file-fold admits verified pure init/step/finish over fixed input.txt (up to 4096 bytes); file-report adds a proved pure final formatter and up to 16 stdout bytes. Both use proof and sampled model only, no generated process or runtime input access during compilation. scoped-loan admits bounded direct shared/exclusive Vec loans to Unit helpers (uniform arity one or two, distinct lenders) with exact finite model validation, without executing the generated ELF during build. heap-map admits bounded one-frame legacy u64/u64 Copy maps with capacities 0/2/4/8/16/32/64/128/256/512/1024/2048/4096 (minimum tier selected from literal reserve sites); through 256 slots up to 64 operations and three positive reserve sites, above 256 slots a sparse profile up to 16 operations and two positive reserve sites. The distinct typed bool/u8/i16/u64 Copy maps admit capacities 0/2/4/8, up to 64 operations and three positive reserve sites, and byte-domain u64 status/u8 payload or literal return. Both dialects have up to two live owners, explicit move/drop and exact finite modeled allocation histories, without executing the generated ELF during compilation. heap-set admits bounded standalone HashSet of exact bool/u8/i16/u64 keys, capacities 0/2/4/8, at most 64 operations, two live owners and three positive reserve sites, distinct read-only duplicate insertion and Bool or byte-domain u64 return, exact finite model validation without executing the generated ELF during compilation. All require proof and profile-specific validation. Never overwrites an existing output.";
    "build-object", "FILE.rb --entry NAME -o OUTPUT.o", "Emit verified freestanding x86-64 ELF relocatable object.";
    "build-linear-object", "FILE.rb --entry NAME -o OUTPUT.o", "Emit object only after independent linear certification.";
    "build-scalar-object", "FILE.rb --entry NAME -o OUTPUT.o", "Emit the checked external scalar transport ABI.";
    "build-linear-scalar-object", "FILE.rb --entry NAME -o OUTPUT.o", "Same scalar ABI with independent linear source admission. Object entry and output path must be explicit; no Linux startup wrapper.";
    "run", "FILE.rb", "Compare MIR and native process exit values for main() on Linux x86-64. On agreement, return the program's exit status (low eight bits).";
    "validate", "FILE.rb", "Require the decoded ELF model, MIR and actual ELF to agree for this run. Unsupported instructions are inconclusive, never a successful validation.";
    "prove", "FILE.rproof", "Check a closed explicit dependent proof term. No SMT fallback or proof search.";
    "prove-module", "FILE.rmodule", "Check all declarations of a closed named proof module in order.";
    "certify-linear", "FILE.rb [--emit-certificates OUTPUT.json]", "Require independent certificates for all UNSAT queries of ordinary verification.";
    "build-linear", "FILE.rb [-o OUTPUT]", "Build only with a certified linear admission, without fallback.";
    "certify-query", "QUERY.smt2", "Emit a checked linear certificate to stdout (no external solver).";
    "check-linear-query", "QUERY.smt2 CERTIFICATE", "Independently check an exact query and supplied certificate.";
}
