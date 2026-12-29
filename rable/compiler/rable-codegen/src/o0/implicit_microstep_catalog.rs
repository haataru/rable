//! Shared exact byte microstep site traversal; no independent producer.
use super::implicit_byte_owner::Step;
use std::collections::BTreeSet;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit O0 relocatable: {s}")
}
pub(super) fn resolve<'a>(steps: &'a [Step], path: &[usize]) -> R<&'a Step> {
    let (&index, rest) = path
        .split_first()
        .ok_or_else(|| err("missing source microstep"))?;
    let step = steps
        .get(index)
        .ok_or_else(|| err("source microstep index"))?;
    if rest.is_empty() {
        return Ok(step);
    }
    let (&branch, rest) = rest
        .split_first()
        .ok_or_else(|| err("missing microstep arm"))?;
    let Step::Choose { yes, no, .. } = step else {
        return Err(err("nonchoose microstep path"));
    };
    resolve(
        match branch {
            0 => yes,
            1 => no,
            _ => return Err(err("invalid microstep arm")),
        },
        rest,
    )
}
pub(super) fn call_sites(
    steps: &[Step],
    packet: usize,
    parent: &[usize],
    out: &mut BTreeSet<(usize, Vec<usize>)>,
) {
    for (i, step) in steps.iter().enumerate() {
        let mut path = parent.to_vec();
        path.push(i);
        match step {
            Step::Call { .. } => {
                out.insert((packet, path));
            }
            Step::Choose { yes, no, .. } => {
                let mut p = path.clone();
                p.push(0);
                call_sites(yes, packet, &p, out);
                path.push(1);
                call_sites(no, packet, &path, out);
            }
            _ => {}
        }
    }
}
