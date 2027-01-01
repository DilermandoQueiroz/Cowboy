use std::fmt;

use crate::blade_sign::blade_sign;
use crate::{Float, Scalar};

pub type Mask = u32;
pub const MAX_AXES: usize = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    TooManyAxes,
    UnsupportedSignature,
    WrongLength,
    MaskOutOfRange,
    DegenerateMetric,
    ReverseProductNotScalar,
    ReverseProductZero,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Error::TooManyAxes => "an algebra has at most 5 axes",
            Error::UnsupportedSignature => "an algebra has at most one null axis",
            Error::WrongLength => "a multivector needs one coefficient per blade",
            Error::MaskOutOfRange => "the mask names an axis that the algebra does not have",
            Error::DegenerateMetric => {
                "the pseudoscalar has no inverse in an algebra with a null axis"
            }
            Error::ReverseProductNotScalar => "x ~x is not a scalar within the tolerance",
            Error::ReverseProductZero => "x ~x is zero",
        })
    }
}

impl std::error::Error for Error {}

/// The geometric algebra Cl(p,q,r): the null axis first, then the positive and the negative ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Algebra {
    squares: [i8; MAX_AXES],
    n: u8,
}

impl Algebra {
    pub fn new(p: usize, q: usize, r: usize) -> Result<Self, Error> {
        if r > 1 {
            return Err(Error::UnsupportedSignature);
        }
        let n = p.saturating_add(q).saturating_add(r);
        if n > MAX_AXES {
            return Err(Error::TooManyAxes);
        }
        let mut squares = [0; MAX_AXES];
        squares[r..r + p].fill(1);
        squares[r + p..n].fill(-1);
        Ok(Self {
            squares,
            n: n as u8,
        })
    }

    /// The number of axes, p + q + r.
    pub fn axes(&self) -> usize {
        self.n.into()
    }

    /// The number of basis blades, which is the length of a dense multivector.
    pub fn blades(&self) -> usize {
        1 << self.n
    }

    /// The product of two basis blades, as the resulting blade and its coefficient: -1, 0 or 1.
    pub fn blade_product(&self, a: Mask, b: Mask) -> Result<(Mask, i8), Error> {
        if (a | b) >> self.n != 0 {
            return Err(Error::MaskOutOfRange);
        }
        Ok((a ^ b, blade_sign(self.metric(), a, b)))
    }

    /// Writes the geometric product `x y` to `out`.
    ///
    /// Terms are added in ascending order of the left mask. A term with a shared null axis is
    /// skipped, so an infinite coefficient there does not produce NaN.
    pub fn geometric<S: Scalar>(&self, x: &[S], y: &[S], out: &mut [S]) -> Result<(), Error> {
        self.product(x, y, out, |_, _| true)
    }

    /// Writes the outer product `x ^ y` to `out`: the part of grade r + s, for blades of grades r and s.
    pub fn outer<S: Scalar>(&self, x: &[S], y: &[S], out: &mut [S]) -> Result<(), Error> {
        self.product(x, y, out, |a, b| a & b == 0)
    }

    /// Writes the left contraction `x ⌋ y` to `out`: the part of grade s - r, for blades of grades r and s.
    pub fn left_contraction<S: Scalar>(
        &self,
        x: &[S],
        y: &[S],
        out: &mut [S],
    ) -> Result<(), Error> {
        self.product(x, y, out, |a, b| a & b == a)
    }

    /// Writes the right contraction `x ⌊ y` to `out`: the part of grade r - s, for blades of grades r and s.
    pub fn right_contraction<S: Scalar>(
        &self,
        x: &[S],
        y: &[S],
        out: &mut [S],
    ) -> Result<(), Error> {
        self.product(x, y, out, |a, b| a & b == b)
    }

    /// Writes `<x y>_0` to `out`, where only the scalar can be non-zero. No reversion is applied.
    pub fn scalar_product<S: Scalar>(&self, x: &[S], y: &[S], out: &mut [S]) -> Result<(), Error> {
        self.product(x, y, out, |a, b| a == b)
    }

    /// Writes `<~x x>_0` to `out`, where only the scalar can be non-zero. It may be negative.
    pub fn norm_squared<S: Scalar>(&self, x: &[S], out: &mut [S]) -> Result<(), Error> {
        self.check_lengths(&[x.len(), out.len()])?;
        out.fill(S::ZERO);
        for (a, &c) in (0..).zip(x) {
            let sign = blade_sign(self.metric(), a, a);
            out[0] = add(out[0], sign, || reversed(grade_of(a), c) * c);
        }
        Ok(())
    }

    /// Writes `~x` to `out`: the sign of grade k is (-1)^(k(k-1)/2).
    pub fn reverse<S: Scalar>(&self, x: &[S], out: &mut [S]) -> Result<(), Error> {
        self.by_grade(x, out, reversed)
    }

    /// Writes the grade involution of `x` to `out`: the sign of grade k is (-1)^k.
    pub fn involute<S: Scalar>(&self, x: &[S], out: &mut [S]) -> Result<(), Error> {
        self.by_grade(x, out, |k, c| signed(k, c))
    }

    /// Writes the reverse of the involution of `x` to `out`: the sign of grade k is (-1)^(k(k+1)/2).
    pub fn conjugate<S: Scalar>(&self, x: &[S], out: &mut [S]) -> Result<(), Error> {
        self.by_grade(x, out, |k, c| signed(k * (k + 1) / 2, c))
    }

    /// Writes the part of `x` of the given grade to `out`. It is zero for a grade above the number of axes.
    pub fn grade<S: Scalar>(&self, x: &[S], grade: usize, out: &mut [S]) -> Result<(), Error> {
        self.by_grade(x, out, |k, c| if k == grade { c } else { S::ZERO })
    }

    /// Writes the right complement `J(x)` to `out`: `a ^ J(a) = I` for every basis blade a.
    pub fn right_complement<S: Scalar>(&self, x: &[S], out: &mut [S]) -> Result<(), Error> {
        self.complement(x, out, |a, rest| blade_sign(self.metric(), a, rest))
    }

    /// Writes the left complement `J'(x)` to `out`: `J'(a) ^ a = I` for every basis blade a.
    pub fn left_complement<S: Scalar>(&self, x: &[S], out: &mut [S]) -> Result<(), Error> {
        self.complement(x, out, |a, rest| blade_sign(self.metric(), rest, a))
    }

    /// Writes the regressive product `J'(J(x) ^ J(y))` to `out`.
    pub fn regressive<S: Scalar>(&self, x: &[S], y: &[S], out: &mut [S]) -> Result<(), Error> {
        let mut buffers = [[S::ZERO; 1 << MAX_AXES]; 3];
        let [left, right, outer] = buffers.each_mut().map(|b| &mut b[..self.blades()]);
        self.right_complement(x, left)?;
        self.right_complement(y, right)?;
        self.outer(left, right, outer)?;
        self.left_complement(outer, out)
    }

    /// Writes the polarity `x I^-1` to `out`, or returns `DegenerateMetric` if there is a null axis.
    pub fn polarity<S: Scalar>(&self, x: &[S], out: &mut [S]) -> Result<(), Error> {
        let i = self.pseudoscalar();
        let square = blade_sign(self.metric(), i, i);
        if square == 0 {
            return Err(Error::DegenerateMetric);
        }
        self.complement(x, out, |a, _| square * blade_sign(self.metric(), a, i))
    }

    /// Writes `~x / s` to `out`, where s is the scalar part of `x ~x`, if `x ~x` counts as a non-zero scalar.
    ///
    /// It counts as a scalar when each of its other coefficients is at most `tolerance * |s|` in
    /// absolute value. The result is an exact two-sided inverse, up to rounding, only when those
    /// coefficients are zero. With a positive tolerance it can be approximate, or `x` may have no
    /// inverse: in Cl(1,0), `1 - e1` with tolerance 1 succeeds, and it is a zero divisor.
    ///
    /// Otherwise, and when `x ~x` is not finite or the tolerance is negative or NaN,
    /// the error is `ReverseProductNotScalar`, which does not say whether `x` has an inverse.
    ///
    /// `ReverseProductZero` means that `x` has no inverse, unless `x ~x` is zero only through underflow or
    /// rounding. The result itself can overflow to infinity when s is small.
    pub fn inverse_via_reverse<S: Float>(
        &self,
        x: &[S],
        tolerance: S,
        out: &mut [S],
    ) -> Result<(), Error> {
        self.check_lengths(&[x.len(), out.len()])?;
        let mut buffers = [[S::ZERO; 1 << MAX_AXES]; 2];
        let [reverse, product] = buffers.each_mut().map(|b| &mut b[..self.blades()]);
        self.reverse(x, reverse)?;
        self.geometric(x, reverse, product)?;

        let s = product[0];
        let valid = tolerance >= S::ZERO && product.iter().all(|p| p.is_finite());
        if valid && product.iter().all(|&p| p == S::ZERO) {
            return Err(Error::ReverseProductZero);
        }
        let is_scalar = product[1..].iter().all(|p| p.abs() <= tolerance * s.abs());
        if !valid || !is_scalar {
            return Err(Error::ReverseProductNotScalar);
        }
        self.by_grade(x, out, |k, c| reversed(k, c) / s)
    }

    fn complement<S: Scalar>(
        &self,
        x: &[S],
        out: &mut [S],
        sign: impl Fn(Mask, Mask) -> i8,
    ) -> Result<(), Error> {
        self.check_lengths(&[x.len(), out.len()])?;
        for (rest, out) in (0..).zip(out) {
            let a = self.pseudoscalar() ^ rest;
            *out = add(S::ZERO, sign(a, rest), || x[a as usize]);
        }
        Ok(())
    }

    fn pseudoscalar(&self) -> Mask {
        (1 << self.n) - 1
    }

    fn product<S: Scalar>(
        &self,
        x: &[S],
        y: &[S],
        out: &mut [S],
        keep: impl Fn(usize, usize) -> bool,
    ) -> Result<(), Error> {
        self.check_lengths(&[x.len(), y.len(), out.len()])?;
        for (k, sum) in out.iter_mut().enumerate() {
            *sum = S::ZERO;
            for (a, &left) in x.iter().enumerate() {
                let b = a ^ k;
                if keep(a, b) {
                    let sign = blade_sign(self.metric(), a as Mask, b as Mask);
                    *sum = add(*sum, sign, || left * y[b]);
                }
            }
        }
        Ok(())
    }

    fn by_grade<S: Scalar>(
        &self,
        x: &[S],
        out: &mut [S],
        part: impl Fn(usize, S) -> S,
    ) -> Result<(), Error> {
        self.check_lengths(&[x.len(), out.len()])?;
        for ((a, &c), out) in (0..).zip(x).zip(out) {
            *out = part(grade_of(a), c);
        }
        Ok(())
    }

    fn check_lengths(&self, lengths: &[usize]) -> Result<(), Error> {
        if lengths.iter().any(|&length| length != self.blades()) {
            return Err(Error::WrongLength);
        }
        Ok(())
    }

    fn metric(&self) -> &[i8] {
        &self.squares[..usize::from(self.n)]
    }
}

fn grade_of(a: Mask) -> usize {
    a.count_ones() as usize
}

/// Multiplies `c` by (-1)^exponent.
fn signed<S: Scalar>(exponent: usize, c: S) -> S {
    if exponent.is_multiple_of(2) { c } else { -c }
}

fn reversed<S: Scalar>(grade: usize, c: S) -> S {
    signed(grade * grade.saturating_sub(1) / 2, c)
}

/// Adds `sign * term()` to `sum`. A term with sign 0 is not computed.
fn add<S: Scalar>(sum: S, sign: i8, term: impl FnOnce() -> S) -> S {
    match sign {
        0 => sum,
        1 => sum + term(),
        _ => sum - term(),
    }
}
