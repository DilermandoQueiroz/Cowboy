mod common;

use common::{axes, blade, regression_cases, sort_axes, supported};
use cowboy_core::{Algebra, Error};

type Binary = fn(&Algebra, &[i64], &[i64], &mut [i64]) -> Result<(), Error>;

const BINARY: [Binary; 4] = [
    Algebra::outer,
    Algebra::left_contraction,
    Algebra::right_contraction,
    Algebra::scalar_product,
];

fn binary(op: Binary, algebra: &Algebra, x: &[i64], y: &[i64]) -> Vec<i64> {
    let mut out = vec![1; algebra.blades()];
    op(algebra, x, y, &mut out).unwrap();
    out
}

fn scaled(algebra: &Algebra, (mask, sign): (usize, i8)) -> Vec<i64> {
    blade(algebra, mask)
        .iter()
        .map(|c| c * i64::from(sign))
        .collect()
}

#[test]
fn products_keep_the_stated_grade_of_the_sorted_axes() {
    let kept: [fn(usize, usize) -> Option<usize>; 4] = [
        |r, s| Some(r + s),
        |r, s| s.checked_sub(r),
        |r, s| r.checked_sub(s),
        |_, _| Some(0),
    ];
    for (algebra, metric) in supported() {
        for a in 0..algebra.blades() {
            for b in 0..algebra.blades() {
                let (mask, sign) = sort_axes(&metric, a, b);
                for (i, (op, kept)) in BINARY.into_iter().zip(kept).enumerate() {
                    let keep = kept(axes(a).len(), axes(b).len()) == Some(axes(mask).len());
                    let expected = scaled(&algebra, (mask, if keep { sign } else { 0 }));
                    let result = binary(op, &algebra, &blade(&algebra, a), &blade(&algebra, b));
                    assert_eq!(result, expected, "{metric:?} {i} {a} {b}");
                }
            }
        }
    }
}

#[test]
fn outer_has_an_identity_and_ignores_the_metric() {
    for (algebra, metric) in supported() {
        let euclidean = Algebra::new(metric.len(), 0, 0).unwrap();
        let x: Vec<_> = (2..).take(algebra.blades()).collect();
        let y: Vec<_> = x.iter().map(|c| c * c - 40).collect();
        let outer = |x: &[i64], y: &[i64]| binary(Algebra::outer, &algebra, x, y);
        assert_eq!(outer(&x, &y), binary(Algebra::outer, &euclidean, &x, &y));
        assert_eq!(outer(&blade(&algebra, 0), &x), x);
        assert_eq!(outer(&x, &blade(&algebra, 0)), x);
        let vector: Vec<_> = (0..x.len())
            .map(|a| if axes(a).len() == 1 { x[a] } else { 0 })
            .collect();
        assert_eq!(outer(&vector, &vector), vec![0; algebra.blades()]);
    }
}

#[test]
fn regression_cases_pass() {
    let binary_cases = [("op", 6), ("lc", 7), ("rc", 5), ("sp", 4)];
    for (op, (name, count)) in BINARY.into_iter().zip(binary_cases) {
        let cases = regression_cases(name);
        assert_eq!(cases.len(), count, "{name}");
        for case in cases {
            let result = binary(op, &case.algebra, &case.args[0], &case.args[1]);
            assert_eq!(result, case.expected, "{}", case.id);
        }
    }
}

#[test]
fn wrong_lengths_are_errors() {
    let algebra = Algebra::new(3, 0, 0).unwrap();
    for op in BINARY {
        for (x, y, out) in [(7, 8, 8), (8, 9, 8), (8, 8, 7)] {
            let result = op(&algebra, &vec![0; x], &vec![0; y], &mut vec![0; out]);
            assert_eq!(result, Err(Error::WrongLength));
        }
    }
}
