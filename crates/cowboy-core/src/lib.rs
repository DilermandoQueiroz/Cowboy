//! The reference that defines Cowboy's geometric algebra, written to be clear and not fast.
//!
//! A basis blade is a mask: bit `i` set means that axis `i` is a factor, in ascending bit order.
//! Coefficient `i` of a dense multivector belongs to the blade with mask `i`, so Cl(3,0) is stored
//! as `1, e1, e2, e12, e3, e13, e23, e123`.
#![forbid(unsafe_code)]

mod algebra;
mod blade_sign;
mod scalar;

pub use algebra::{Algebra, Error, MAX_AXES, Mask};
pub use scalar::{Float, Scalar};
