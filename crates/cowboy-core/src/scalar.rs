use std::ops::{Add, Div, Mul, Neg, Sub};

/// A coefficient type. `i64` is for exact tests with small coefficients: overflow is not reported.
pub trait Scalar:
    Copy + PartialEq + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Neg<Output = Self>
{
    const ZERO: Self;
    const ONE: Self;
}

impl Scalar for f32 {
    const ZERO: Self = 0.0;
    const ONE: Self = 1.0;
}

impl Scalar for f64 {
    const ZERO: Self = 0.0;
    const ONE: Self = 1.0;
}

impl Scalar for i64 {
    const ZERO: Self = 0;
    const ONE: Self = 1;
}

/// A floating-point coefficient type, for the operations that divide.
pub trait Float: Scalar + PartialOrd + Div<Output = Self> {
    fn abs(self) -> Self;
    fn is_finite(self) -> bool;
}

impl Float for f32 {
    fn abs(self) -> Self {
        self.abs()
    }

    fn is_finite(self) -> bool {
        self.is_finite()
    }
}

impl Float for f64 {
    fn abs(self) -> Self {
        self.abs()
    }

    fn is_finite(self) -> bool {
        self.is_finite()
    }
}
