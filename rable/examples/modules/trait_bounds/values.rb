pub trait Pick {
    fn pick(self:Self, other:Self) -> Self;
}

pub trait ReadingPick {
    fn pick(self:Self, other:Self) -> Self;
}

pub struct Reading { value:u64 }

impl ReadingPick for Reading {
    #[verified]
    #[total]
    fn pick(self:Reading, other:Reading) -> Reading
        ensures { result.value == old(self).value }
    {
        return self;
    }
}

impl Pick for bool {
    #[verified]
    #[total]
    fn pick(self:bool, other:bool) -> bool
        ensures { result == old(self) }
    {
        return self;
    }
}

impl Pick for u64 {
    #[verified]
    #[total]
    fn pick(self:u64, other:u64) -> u64
        ensures { result == old(self) }
    {
        return self;
    }
}
