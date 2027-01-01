/// Returns the sign of the product of blades `a` and `b`, or 0 when they share a null axis.
///
/// The product is this sign times the blade `a ^ b`. Requires entries of `metric` in {-1, 0, 1}
/// and no mask bit at or above `metric.len()`.
pub(crate) fn blade_sign(metric: &[i8], a: u32, b: u32) -> i8 {
    let mut coeff: i8 = 1;
    let mut odd = false;
    let mut i: usize = 0;
    while i < metric.len() {
        let in_a = (a >> i) & 1 == 1;
        let in_b = (b >> i) & 1 == 1;
        if in_a {
            if odd {
                coeff = -coeff;
            }
            if in_b {
                coeff *= metric[i];
            }
        }
        if in_b {
            odd = !odd;
        }
        i += 1;
    }
    coeff
}
