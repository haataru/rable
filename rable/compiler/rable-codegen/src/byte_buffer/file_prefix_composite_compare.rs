//! Preserve the original comparator regression namespace.
#[cfg(test)]
mod tests {
    use crate::file_prefix_compare::expected_descriptors;
    use rable_semantics::{
        DescriptorEvent, DescriptorRole, FileClosePolicy, FileOpenPolicy,
        FilePrefixCompositePolicy, OpenFailure, ResourceFixtureAllocation as A,
    };
    #[test]
    fn exact_descriptor_order_distinguishes_explicit_close_failure_from_early_drop() {
        use DescriptorRole::{Directory, Probe, Readable};
        let p = FilePrefixCompositePolicy {
            max_bytes: 1,
            open: FileOpenPolicy::Deny(OpenFailure::DirectoryClose),
            reads: &[],
            close: FileClosePolicy::Error,
            allocations: &[A::Available; 3],
        };
        assert_eq!(
            expected_descriptors(p),
            [
                DescriptorEvent::Acquired(Probe),
                DescriptorEvent::Acquired(Directory),
                DescriptorEvent::Acquired(Readable),
                DescriptorEvent::Released {
                    role: Directory,
                    success: false
                },
                DescriptorEvent::Released {
                    role: Probe,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Readable,
                    success: true
                },
            ]
        );
        assert_eq!(
            expected_descriptors(FilePrefixCompositePolicy {
                open: FileOpenPolicy::Deny(OpenFailure::ReadableStat),
                ..p
            }),
            [
                DescriptorEvent::Acquired(Probe),
                DescriptorEvent::Acquired(Directory),
                DescriptorEvent::Acquired(Readable),
                DescriptorEvent::Released {
                    role: Readable,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Directory,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Probe,
                    success: true
                },
            ]
        );
    }
}
