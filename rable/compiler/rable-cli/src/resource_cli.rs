//! Explicit proof-only resource program checker. No execution or ELF emission.
use super::{project, report_json};
use rable_logic::{ResourceProofError, verify_resource_program};
use std::path::Path;

pub(super) fn verify(path: &Path, json: bool) -> Result<u8, String> {
    let program = match project::load_resource(path) {
        Ok(program) => program,
        Err(failure) => {
            if json {
                println!("{}", report_json::document(path, &Err(failure)));
                return Ok(1);
            }
            return Err(failure.human(path));
        }
    };
    let result = verify_resource_program(&program);
    let (status,description,queries,peak,verified)=match &result {
        Ok(proof)=> ("verified", "All modeled ordinary resource contracts proved; executable admission is not implemented for this profile".to_owned(), proof.proof_queries(),proof.bounds().iter().map(|b|b.peak_owners).max().unwrap_or(0),true),
        Err(ResourceProofError::Structural(e))=>("error",format!("resource structural check: {e:?}"),0,0,false),
        Err(ResourceProofError::Unknown { function, obligation })=>("unknown",format!("function {function}: {obligation}"),0,0,false),
    };
    if json {
        let mut out = String::from(
            "{\"schema_version\":1,\"profile\":\"compositional-resource-proof-only\",\"file\":",
        );
        report_json::quoted(&mut out, &path.to_string_lossy());
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, status);
        out.push_str(&format!(",\"admitted\":false,\"proof_verified\":{verified},\"execution_supported\":false,\"proof_queries\":{queries},\"peak_owners\":{peak},\"diagnostics\":[],\"findings\":[{{\"id\":1,\"function\":\"resource-program\",\"obligation\":"));
        report_json::quoted(&mut out, &description);
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, if verified { "proved" } else { status });
        out.push_str(",\"counterexample\":[]}]}");
        println!("{out}");
    } else {
        println!("{}: {status}: {description}", path.display());
        if verified {
            println!(
                "{queries} proof queries; maximum relative owned-resource peak {peak}. No executable emitted."
            );
        }
    }
    Ok(if verified { 0 } else { 1 })
}
