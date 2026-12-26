pub trait Rating { fn rating(self:Self)->u64; }

impl Rating for u64 {
    #[total]
    fn rating(self:u64)->u64
        ensures { result == old(self) }
    { return self; }
}

impl Rating for bool {
    #[total]
    fn rating(self:bool)->u64
        ensures { result == 1 || result == 0 }
        ensures { !old(self) || result == 1 }
    {
        if self { return 1; }
        return 0;
    }
}
