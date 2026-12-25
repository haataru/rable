pub trait Magnitude {
    fn magnitude(self:Self) -> u64;
}

pub trait Choose {
    fn choose(self:Self, other:Self) -> Self;
}

pub struct Distance { value:u64 }

impl Magnitude for Distance {
    #[verified]
    #[total]
    fn magnitude(self:Distance) -> u64
        ensures { result == old(self).value }
    {
        return self.value;
    }
}

impl Magnitude for u64 {
    #[verified]
    #[total]
    fn magnitude(self:u64) -> u64
        ensures { result == old(self) }
    {
        return self;
    }
}

impl Choose for Distance {
    #[verified]
    #[total]
    fn choose(self:Distance, other:Distance) -> Distance
        ensures { result.value == old(other).value }
    {
        return other;
    }
}

impl Choose for bool {
    #[verified]
    #[total]
    fn choose(self:bool, other:bool) -> bool
        ensures { result == old(self) }
    {
        return self;
    }
}
