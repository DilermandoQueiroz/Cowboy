mod common;

use common::{axes, blade, regression_cases, sort, sort_axes, supported};
use cowboy_core::{Algebra, Error};
use serde_json::Value;

type Unary = fn(&Algebra, &[i64], &mut [i64]) -> Result<(), Error>;
type Binary = fn(&Algebra, &[i64], &[i64], &mut [i64]) -> Result<(), Error>;

const UNARY: [Unary; 4] = [
    Algebra::reverse,
    Algebra::involute,
    Algebra::conjugate,
    Algebra::norm_squared,
];
const BINARY: [Binary; 4] = [
    Algebra::outer,
    Algebra::left_contraction,
    Algebra::right_contraction,
    Algebra::scalar_product,
];

fn unary(op: Unary, algebra: &Algebra, x: &[i64]) -> Vec<i64> {
    let mut out = vec![1; algebra.blades()];
    op(algebra, x, &mut out).unwrap();
    out
}

fn binary(op: Binary, algebra: &Algebra, x: &[i64], y: &[i64]) -> Vec<i64> {
    let mut out = vec![1; algebra.blades()];
    op(algebra, x, y, &mut out).unwrap();
    out
}

fn grade(algebra: &Algebra, x: &[i64], k: usize) -> Vec<i64> {
    let mut out = vec![1; algebra.blades()];
    algebra.grade(x, k, &mut out).unwrap();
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
fn involutions_reverse_and_negate_the_axes() {
    for (algebra, metric) in supported() {
        for a in 0..algebra.blades() {
            let backwards: Vec<_> = axes(a).into_iter().rev().collect();
            let (_, reverse) = sort(&metric, backwards.clone());
            let involute = axes(a).iter().fold(1, |sign, _| -sign);
            let norm = sort(&metric, [backwards, axes(a)].concat());
            let expected = [(a, reverse), (a, involute), (a, reverse * involute), norm];
            for (op, expected) in UNARY.into_iter().zip(expected) {
                let result = unary(op, &algebra, &blade(&algebra, a));
                assert_eq!(result, scaled(&algebra, expected), "{metric:?} {a}");
            }
        }
    }
}

#[test]
fn norm_squared_has_no_cross_terms() {
    for (algebra, metric) in supported() {
        let x: Vec<_> = (2..).take(algebra.blades()).collect();
        let square = |a: usize| {
            axes(a)
                .iter()
                .map(|&i| i64::from(metric[i]))
                .product::<i64>()
        };
        let mut expected = vec![0; algebra.blades()];
        expected[0] = (0..x.len()).map(|a| square(a) * x[a] * x[a]).sum();
        assert_eq!(
            unary(Algebra::norm_squared, &algebra, &x),
            expected,
            "{metric:?}"
        );
    }
    let null = Algebra::new(0, 0, 1).unwrap();
    let mut out = [0.0; 2];
    null.norm_squared(&[1.0, f64::INFINITY], &mut out).unwrap();
    assert_eq!(out, [1.0, 0.0]);
}

#[test]
fn involutions_undo_themselves_and_respect_the_product() {
    for (algebra, metric) in supported() {
        let product = |x: &[i64], y: &[i64]| binary(Algebra::geometric, &algebra, x, y);
        let [reverse, involute, conjugate] =
            [UNARY[0], UNARY[1], UNARY[2]].map(|op| move |x: &[i64]| unary(op, &algebra, x));
        for a in (0..algebra.blades()).map(|a| blade(&algebra, a)) {
            assert_eq!(reverse(&reverse(&a)), a, "{metric:?}");
            assert_eq!(involute(&involute(&a)), a, "{metric:?}");
            assert_eq!(conjugate(&conjugate(&a)), a, "{metric:?}");
            for b in (0..algebra.blades()).map(|b| blade(&algebra, b)) {
                let ab = product(&a, &b);
                assert_eq!(reverse(&ab), product(&reverse(&b), &reverse(&a)));
                assert_eq!(involute(&ab), product(&involute(&a), &involute(&b)));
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
        let vector = grade(&algebra, &x, 1);
        assert_eq!(outer(&vector, &vector), vec![0; algebra.blades()]);
    }
}

#[test]
fn grade_parts_select_by_axis_count_and_sum_to_the_whole() {
    for (algebra, metric) in supported() {
        let x: Vec<_> = (2..).take(algebra.blades()).collect();
        let mut sum = vec![0; algebra.blades()];
        for k in 0..=metric.len() + 1 {
            let part = grade(&algebra, &x, k);
            for (a, &c) in part.iter().enumerate() {
                assert_eq!(
                    c,
                    if axes(a).len() == k { x[a] } else { 0 },
                    "{metric:?} {k}"
                );
                sum[a] += c;
            }
        }
        assert_eq!(sum, x);
    }
}

#[test]
fn duality_matches_sorting_the_axes() {
    for (algebra, metric) in supported() {
        let all = algebra.blades() - 1;
        let right = |a: usize| (all ^ a, sort_axes(&metric, a, all ^ a).1);
        let left = |a: usize| (all ^ a, sort_axes(&metric, all ^ a, a).1);
        let volume: i8 = metric.iter().product();
        for a in 0..=all {
            let x = blade(&algebra, a);
            let result = unary(Algebra::right_complement, &algebra, &x);
            assert_eq!(result, scaled(&algebra, right(a)), "{metric:?} {a}");
            let result = unary(Algebra::left_complement, &algebra, &x);
            assert_eq!(result, scaled(&algebra, left(a)), "{metric:?} {a}");

            if volume == 0 {
                let result = algebra.polarity(&x, &mut x.clone());
                assert_eq!(result, Err(Error::DegenerateMetric), "{metric:?}");
            } else {
                let backwards = axes(all).into_iter().rev();
                let (mask, sign) = sort(&metric, axes(a).into_iter().chain(backwards).collect());
                let result = unary(Algebra::polarity, &algebra, &x);
                assert_eq!(
                    result,
                    scaled(&algebra, (mask, sign * volume)),
                    "{metric:?} {a}"
                );
            }

            for b in 0..=all {
                let ((p, s), (q, t)) = (right(a), right(b));
                let (joined, u) = if p & q == 0 {
                    sort_axes(&metric, p, q)
                } else {
                    (0, 0)
                };
                let (mask, v) = left(joined);
                let result = binary(Algebra::regressive, &algebra, &x, &blade(&algebra, b));
                assert_eq!(
                    result,
                    scaled(&algebra, (mask, s * t * u * v)),
                    "{metric:?} {a} {b}"
                );
            }
        }
    }
}

#[test]
fn complements_undo_each_other_and_duality_ignores_the_metric() {
    let [right, left]: [Unary; 2] = [Algebra::right_complement, Algebra::left_complement];
    for (algebra, metric) in supported() {
        let euclidean = Algebra::new(metric.len(), 0, 0).unwrap();
        let x: Vec<_> = (2..).take(algebra.blades()).collect();
        let y: Vec<_> = x.iter().map(|c| c * c - 40).collect();
        assert_eq!(unary(left, &algebra, &unary(right, &algebra, &x)), x);
        assert_eq!(unary(right, &algebra, &unary(left, &algebra, &x)), x);
        for op in [right, left] {
            assert_eq!(unary(op, &algebra, &x), unary(op, &euclidean, &x));
        }
        let regressive = |x: &[i64], y: &[i64]| binary(Algebra::regressive, &algebra, x, y);
        assert_eq!(
            regressive(&x, &y),
            binary(Algebra::regressive, &euclidean, &x, &y)
        );
        let identity = blade(&algebra, algebra.blades() - 1);
        assert_eq!(regressive(&identity, &x), x);
        assert_eq!(regressive(&x, &identity), x);
    }
}

#[test]
fn duality_regression_cases_pass() {
    let cases = regression_cases("regressive", Value::as_i64);
    assert_eq!(cases.len(), 9);
    for case in cases {
        let result = binary(
            Algebra::regressive,
            &case.algebra,
            &case.args[0],
            &case.args[1],
        );
        assert_eq!(Ok(result), case.expected, "{}", case.id);
    }
    let ops: [(Unary, _, _); 3] = [
        (Algebra::right_complement, "right_complement", 6),
        (Algebra::left_complement, "left_complement", 5),
        (Algebra::polarity, "polarity", 3),
    ];
    for (op, name, count) in ops {
        let cases = regression_cases(name, Value::as_i64);
        assert_eq!(cases.len(), count, "{name}");
        for case in cases {
            let mut out = vec![1; case.algebra.blades()];
            let result = op(&case.algebra, &case.args[0], &mut out).map(|()| out);
            let result = result.map_err(|error| match error {
                Error::DegenerateMetric => "degenerate_metric".to_string(),
                other => other.to_string(),
            });
            assert_eq!(result, case.expected, "{}", case.id);
        }
    }
}

#[test]
fn regression_cases_pass() {
    let binary_cases = [("op", 6), ("lc", 7), ("rc", 5), ("sp", 4)];
    for (op, (name, count)) in BINARY.into_iter().zip(binary_cases) {
        let cases = regression_cases(name, Value::as_i64);
        assert_eq!(cases.len(), count, "{name}");
        for case in cases {
            let result = binary(op, &case.algebra, &case.args[0], &case.args[1]);
            assert_eq!(Ok(result), case.expected, "{}", case.id);
        }
    }
    for (op, name) in UNARY.into_iter().zip(["reverse", "involute", "conjugate"]) {
        let cases = regression_cases(name, Value::as_i64);
        assert_eq!(cases.len(), 4, "{name}");
        for case in cases {
            let result = unary(op, &case.algebra, &case.args[0]);
            assert_eq!(Ok(result), case.expected, "{}", case.id);
        }
    }
}

#[test]
fn terms_with_a_shared_null_axis_are_not_computed() {
    let algebra = Algebra::new(0, 0, 1).unwrap();
    let x = [1, i64::MAX];
    assert_eq!(unary(Algebra::norm_squared, &algebra, &x), [1, 0]);
    assert_eq!(binary(Algebra::geometric, &algebra, &x, &[0, 2]), [0, 2]);
}

#[test]
fn wrong_lengths_are_errors() {
    let algebra = Algebra::new(3, 0, 0).unwrap();
    for op in BINARY.into_iter().chain([Algebra::regressive as Binary]) {
        for (x, y, out) in [(7, 8, 8), (8, 9, 8), (8, 8, 7)] {
            let result = op(&algebra, &vec![0; x], &vec![0; y], &mut vec![0; out]);
            assert_eq!(result, Err(Error::WrongLength));
        }
    }
    let duality: [Unary; 3] = [
        Algebra::right_complement,
        Algebra::left_complement,
        Algebra::polarity,
    ];
    for (x, out) in [(7, 8), (8, 9)] {
        for op in UNARY.into_iter().chain(duality) {
            let result = op(&algebra, &vec![0; x], &mut vec![0; out]);
            assert_eq!(result, Err(Error::WrongLength));
        }
        let result = algebra.grade(&vec![0; x], 1, &mut vec![0; out]);
        assert_eq!(result, Err(Error::WrongLength));
    }
}
