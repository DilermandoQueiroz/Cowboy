mod common;

use common::{axes, blade, regression_cases, sort_axes, supported};
use cowboy_core::{Algebra, Error, Float};
use serde_json::Value;

const NOT_SCALAR: Error = Error::ReverseProductNotScalar;
const ZERO: Error = Error::ReverseProductZero;

fn inverse<S: Float>(algebra: &Algebra, x: &[S], tolerance: S) -> Result<Vec<S>, Error> {
    let mut out = vec![S::ONE; algebra.blades()];
    algebra.inverse_via_reverse(x, tolerance, &mut out)?;
    Ok(out)
}

fn product(algebra: &Algebra, x: &[f64], y: &[f64]) -> Vec<f64> {
    let mut out = vec![1.0; algebra.blades()];
    algebra.geometric(x, y, &mut out).unwrap();
    out
}

fn float(x: &[i64]) -> Vec<f64> {
    x.iter().map(|&c| c as f64).collect()
}

fn fraction(value: &Value) -> Option<f64> {
    let Some(text) = value.as_str() else {
        return value.as_f64();
    };
    let (numerator, denominator) = text.split_once('/')?;
    Some(numerator.parse::<f64>().ok()? / denominator.parse::<f64>().ok()?)
}

#[test]
fn blades_are_inverted_through_their_sorted_square() {
    for (algebra, metric) in supported() {
        for a in 0..algebra.blades() {
            let x: Vec<_> = blade(&algebra, a).iter().map(|&c| 2.0 * c as f32).collect();
            let (_, square) = sort_axes(&metric, a, a);
            let expected = match square {
                0 => Err(ZERO),
                _ => Ok(x.iter().map(|c| c * f32::from(square) / 4.0).collect()),
            };
            assert_eq!(inverse(&algebra, &x, 0.0), expected, "{metric:?} {a}");
        }
    }
}

#[test]
fn products_of_vectors_have_a_two_sided_inverse() {
    for (algebra, metric) in supported() {
        let one = float(&blade(&algebra, 0));
        let (mut x, mut s) = (one.clone(), 1);
        for first in [2, 4, 7] {
            let mut v = vec![0; algebra.blades()];
            for (axis, c) in (0..metric.len()).zip(first..) {
                v[1 << axis] = c;
            }
            x = product(&algebra, &x, &float(&v));
            s *= (first..)
                .zip(&metric)
                .map(|(c, &g)| c * c * i64::from(g))
                .sum::<i64>();
        }
        let result = inverse(&algebra, &x, 0.0);
        if s == 0 {
            assert_eq!(result, Err(ZERO), "{metric:?}");
            continue;
        }
        let y = result.unwrap();
        for result in [product(&algebra, &x, &y), product(&algebra, &y, &x)] {
            let close = result
                .iter()
                .zip(&one)
                .all(|(got, want)| (got - want).abs() < 1e-9);
            assert!(close, "{metric:?} {result:?}");
        }
    }
}

/// Cases of the general inverse in which `x ~x` is not a scalar.
const OUT_OF_REACH: [&str; 3] = [
    "\"cl3-inverse-2\"",
    "\"cl3-inverse-4\"",
    "\"pga3-inverse-2\"",
];

#[test]
fn regression_cases_pass() {
    let cases = regression_cases("inverse", fraction);
    assert_eq!(cases.len(), 10);
    for case in cases {
        let result = inverse(&case.algebra, &case.args[0], 0.0);
        if OUT_OF_REACH.contains(&case.id.as_str()) {
            assert_eq!(result, Err(NOT_SCALAR), "{}", case.id);
        } else {
            let result = result.map_err(|error| match error {
                Error::ReverseProductZero => "not_invertible".to_string(),
                other => other.to_string(),
            });
            assert_eq!(result, case.expected, "{}", case.id);
        }
    }
}

#[test]
fn the_tolerance_bounds_the_largest_coefficient_relative_to_the_scalar() {
    let plane = Algebra::new(2, 0, 0).unwrap();
    let x = [2.0, 1.0, 1.0, 0.0];
    assert_eq!(product(&plane, &x, &x), [6.0, 4.0, 4.0, 0.0]);
    assert_eq!(inverse(&plane, &x, 0.75), Ok(x.map(|c| c / 6.0).to_vec()));
    assert_eq!(inverse(&plane, &x, 0.5), Err(NOT_SCALAR));

    assert_eq!(inverse(&plane, &[0.0; 4], f64::INFINITY), Err(ZERO));

    let line = Algebra::new(1, 0, 0).unwrap();
    assert_eq!(inverse(&line, &[1.0, -1.0], 1.0), Ok(vec![0.5, -0.5]));
    assert_eq!(inverse(&line, &[1.0, -1.0], 0.5), Err(NOT_SCALAR));
    let negative = Algebra::new(0, 1, 0).unwrap();
    assert_eq!(inverse(&negative, &[0.0, 1.0], 0.5), Ok(vec![0.0, -1.0]));
}

#[test]
fn a_bad_tolerance_or_product_is_not_a_scalar() {
    for (algebra, metric) in supported() {
        let scalar = |c: f64| {
            let mut x = vec![0.0; algebra.blades()];
            x[0] = c;
            x
        };
        for (c, tolerance) in [
            (1.0, -1.0),
            (1.0, f64::NAN),
            (0.0, -1.0),
            (1e200, 0.0),
            (1e200, f64::INFINITY),
            (f64::INFINITY, f64::INFINITY),
            (f64::NAN, 0.0),
        ] {
            let result = inverse(&algebra, &scalar(c), tolerance);
            assert_eq!(result, Err(NOT_SCALAR), "{metric:?} {c} {tolerance}");
        }
        assert_eq!(
            inverse(&algebra, &scalar(1e-200), 0.0),
            Err(ZERO),
            "{metric:?}"
        );
    }
}

#[test]
fn every_non_scalar_coefficient_is_checked() {
    for (algebra, metric) in supported() {
        for a in (1..algebra.blades()).filter(|&a| [1, 4, 5].contains(&axes(a).len())) {
            let mut x = float(&blade(&algebra, a));
            x[0] = 1.0;
            assert_eq!(
                inverse(&algebra, &x, 0.5),
                Err(NOT_SCALAR),
                "{metric:?} {a}"
            );
        }
    }
}

#[test]
fn rounding_can_cancel_the_product() {
    let algebra = Algebra::new(2, 2, 0).unwrap();
    let mut x = [0.0_f32; 16];
    (x[1], x[2], x[4], x[8]) = (8193.0, 8191.0, 8192.0, 8192.0);
    assert_eq!(inverse(&algebra, &x, 0.0), Err(ZERO));
    assert!(inverse(&algebra, &x.map(f64::from), 0.0).is_ok());
}

#[test]
fn wrong_lengths_are_errors() {
    let algebra = Algebra::new(3, 0, 0).unwrap();
    for (x, out) in [(7, 8), (8, 9)] {
        let result = algebra.inverse_via_reverse(&vec![0.0; x], 0.0, &mut vec![0.0; out]);
        assert_eq!(result, Err(Error::WrongLength));
    }
}
