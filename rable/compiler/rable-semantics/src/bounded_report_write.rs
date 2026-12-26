//! Independent observation of completed abstract responses to one bounded
//! output report. Does not read/write a host stream or consume a compiler plan.

pub const CAPACITY: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteReply {
    Progress(usize),
    ZeroProgress,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completion {
    Complete,
    ZeroProgress,
    WriteError,
    Incomplete,
    Malformed { requested: usize, returned: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReportTooLong;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WriteEvent<'a> {
    pub offset: usize,
    /// The exact active suffix offered to this completed abstract write.
    pub requested: &'a [u8],
    pub reply: WriteReply,
    /// The prefix accepted by this response; zero/error accept nothing.
    pub accepted: &'a [u8],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReportObservation<'a, 'r> {
    pub completion: Completion,
    pub delivered: Vec<u8>,
    /// Completed, well-formed responses only. An invalid reply does not
    /// fabricate a write event or accepted bytes.
    pub events: Vec<WriteEvent<'a>>,
    /// Unobserved suffix. On malformed reply this starts at the invalid
    /// response; on incomplete schedule it is empty.
    pub unused: &'r [WriteReply],
}

/// The target consists only of active bytes, not padded backing storage.
/// Each positive response accepts a prefix of exactly the remaining suffix.
/// Zero/error terminate without retry or additional delivery. A supplied
/// reply is not a claim about a real host or its progress.
pub fn observe<'a, 'r>(
    target: &'a [u8],
    replies: &'r [WriteReply],
) -> Result<ReportObservation<'a, 'r>, ReportTooLong> {
    if target.len() > CAPACITY {
        return Err(ReportTooLong);
    }
    let mut delivered = Vec::with_capacity(target.len());
    let mut events = Vec::with_capacity(target.len());
    let completion = loop {
        let offset = delivered.len();
        let requested = &target[offset..];
        if requested.is_empty() {
            break Completion::Complete;
        }
        let Some(&reply) = replies.get(events.len()) else {
            break Completion::Incomplete;
        };
        let count = match reply {
            WriteReply::Progress(n) if n > 0 && n <= requested.len() => n,
            WriteReply::Progress(n) => {
                break Completion::Malformed {
                    requested: requested.len(),
                    returned: n,
                };
            }
            WriteReply::ZeroProgress | WriteReply::Error => 0,
        };
        let accepted = &requested[..count];
        delivered.extend_from_slice(accepted);
        events.push(WriteEvent {
            offset,
            requested,
            reply,
            accepted,
        });
        match reply {
            WriteReply::Progress(_) => (),
            WriteReply::ZeroProgress => break Completion::ZeroProgress,
            WriteReply::Error => break Completion::WriteError,
        }
    };
    let unused = &replies[events.len()..];
    Ok(ReportObservation {
        completion,
        delivered,
        events,
        unused,
    })
}
