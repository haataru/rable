//! Neutral sealed source/byte/decoded comparison shared by existing Text routes.
use rable_logic::{PreparedComposedTextMachineLayout, TextMachineFrame, TextMachineSite};

// Ordinary callers retain their old sealed layout. Only the explicit append gate can
// supply the separate append layout; the public route cannot obtain it.
pub(crate) trait MachineView<'g> {
    fn graph(&self) -> &rable_logic::PreparedComposedTextGraph<'g>;
    fn frames(&self) -> &[TextMachineFrame];
    fn entry(&self) -> u16;
    #[cfg(any(test, feature = "legacy-cranelift"))]
    fn capacity_limit(&self) -> u64;
    fn max_growth_responses(&self) -> usize;
    fn event_bound(&self) -> usize;
    fn max_depth(&self) -> usize;
    fn max_activations(&self) -> usize;
    fn append_site(&self, _at: TextMachineSite) -> Option<&rable_logic::TextAppendMachineSite> {
        None
    }
}
macro_rules! common_view {
    () => {
        fn graph(&self) -> &rable_logic::PreparedComposedTextGraph<'g> {
            self.graph()
        }
        fn frames(&self) -> &[TextMachineFrame] {
            self.frames()
        }
        fn entry(&self) -> u16 {
            self.entry()
        }
        #[cfg(any(test, feature = "legacy-cranelift"))]
        fn capacity_limit(&self) -> u64 {
            self.capacity_limit()
        }
        fn max_growth_responses(&self) -> usize {
            self.max_growth_responses()
        }
        fn event_bound(&self) -> usize {
            self.event_bound()
        }
        fn max_depth(&self) -> usize {
            self.max_depth()
        }
        fn max_activations(&self) -> usize {
            self.max_activations()
        }
    };
}
impl<'g> MachineView<'g> for PreparedComposedTextMachineLayout<'g> {
    common_view!();
}
impl<'g> MachineView<'g> for rable_logic::PreparedComposedTextAppendLayout<'g> {
    common_view!();
    fn append_site(&self, at: TextMachineSite) -> Option<&rable_logic::TextAppendMachineSite> {
        self.append().site(at)
    }
}

#[path = "composed_text_compare.rs"]
pub(crate) mod compare;
#[path = "composed_text_differential.rs"]
pub(crate) mod differential;
