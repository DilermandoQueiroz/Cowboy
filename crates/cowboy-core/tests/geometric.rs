use cowboy_core::{Algebra, Error, MAX_AXES, Scalar};
use serde_json::Value;

fn supported() -> impl Iterator<Item = (Algebra, Vec<i8>)> {
    let axes = 0..=MAX_AXES;
    axes.clone()
        .flat_map(move |p| axes.clone().map(move |q| (p, q)))
        .flat_map(|(p, q)| [(p, q, 0), (p, q, 1)])
        .filter(|(p, q, r)| p + q + r <= MAX_AXES)
        .map(|(p, q, r)| {
            let metric = [vec![0; r], vec![1; p], vec![-1; q]].concat();
            (Algebra::new(p, q, r).unwrap(), metric)
        })
}

fn sort_axes(metric: &[i8], a: usize, b: usize) -> (usize, i8) {
    let axes = |mask: usize| (0..metric.len()).filter(move |i| mask >> i & 1 == 1);
    let mut word: Vec<usize> = axes(a).chain(axes(b)).collect();
    let mut sign = 1;
    while let Some(k) = (1..word.len()).find(|&k| word[k - 1] >= word[k]) {
        if word[k - 1] == word[k] {
            sign *= metric[word[k]];
            word.drain(k - 1..=k);
        } else {
            word.swap(k - 1, k);
            sign = -sign;
        }
    }
    (word.iter().map(|i| 1 << i).sum(), sign)
}

fn exact_product(metric: &[i8], x: &[i128], y: &[i128]) -> Vec<i128> {
    let mut out = vec![0; x.len()];
    for (a, left) in x.iter().enumerate() {
        for (b, right) in y.iter().enumerate() {
            let (blade, sign) = sort_axes(metric, a, b);
            out[blade] += i128::from(sign) * left * right;
        }
    }
    out
}

fn product<S: Scalar>(algebra: &Algebra, x: &[S], y: &[S]) -> Vec<S> {
    let mut out = vec![S::ONE; algebra.blades()];
    algebra.geometric(x, y, &mut out).unwrap();
    out
}

fn blade(algebra: &Algebra, mask: usize) -> Vec<i64> {
    let mut x = vec![i64::ZERO; algebra.blades()];
    x[mask] = i64::ONE;
    x
}

fn wide(x: &[i64]) -> Vec<i128> {
    x.iter().map(|&c| c.into()).collect()
}

struct Random(u64);

impl Random {
    fn integer(&mut self, bits: u32) -> i64 {
        self.0 = self.0.wrapping_mul(6364136223846793005);
        self.0 = self.0.wrapping_add(1442695040888963407);
        self.0 as i64 >> (63 - bits)
    }

    fn multivector(&mut self, algebra: &Algebra, bits: u32) -> Vec<i64> {
        (0..algebra.blades()).map(|_| self.integer(bits)).collect()
    }
}

#[test]
fn blade_products_match_sorting_the_axes() {
    for (algebra, metric) in supported() {
        for a in 0..algebra.blades() {
            for b in 0..algebra.blades() {
                let (mask, sign) = algebra.blade_product(a as u32, b as u32).unwrap();
                assert_eq!(
                    (mask as usize, sign),
                    sort_axes(&metric, a, b),
                    "{metric:?} {a} {b}"
                );
                let shares_null =
                    (0..metric.len()).any(|i| metric[i] == 0 && a & b & (1 << i) != 0);
                assert_eq!(sign == 0, shares_null, "{metric:?} {a} {b}");
            }
        }
    }
}

#[test]
fn null_axes_come_first() {
    for ((p, q, r), squares) in [((3, 0, 1), [0, 1, 1, 1]), ((2, 1, 1), [0, 1, 1, -1])] {
        let algebra = Algebra::new(p, q, r).unwrap();
        for (axis, square) in squares.into_iter().enumerate() {
            assert_eq!(algebra.blade_product(1 << axis, 1 << axis), Ok((0, square)));
        }
    }
}

#[test]
fn one_is_the_identity_and_the_product_is_associative() {
    for (algebra, _) in supported().filter(|(algebra, _)| algebra.blades() <= 16) {
        let basis: Vec<_> = (0..algebra.blades()).map(|a| blade(&algebra, a)).collect();
        for a in &basis {
            assert_eq!(&product(&algebra, &basis[0], a), a);
            assert_eq!(&product(&algebra, a, &basis[0]), a);
            for b in &basis {
                let ab = product(&algebra, a, b);
                for c in &basis {
                    let bc = product(&algebra, b, c);
                    assert_eq!(product(&algebra, &ab, c), product(&algebra, a, &bc));
                }
            }
        }
    }
}

#[test]
fn dense_products_and_vector_squares_are_exact_in_integers() {
    let mut random = Random(1);
    for (algebra, metric) in supported() {
        let [x, y] = [(); 2].map(|_| random.multivector(&algebra, 20));
        let expected = exact_product(&metric, &wide(&x), &wide(&y));
        assert_eq!(wide(&product(&algebra, &x, &y)), expected, "{metric:?}");

        let mut v = vec![0; algebra.blades()];
        let mut square = vec![0; algebra.blades()];
        for (axis, &g) in metric.iter().enumerate() {
            v[1 << axis] = random.integer(20);
            square[0] += i64::from(g) * v[1 << axis].pow(2);
        }
        assert_eq!(product(&algebra, &v, &v), square, "{metric:?}");
    }
}

#[test]
fn regression_cases_pass() {
    let text = include_str!("../../../tests/data/regression-cases.json");
    let data: Value = serde_json::from_str(text).unwrap();
    let cases = data["cases"].as_array().unwrap();
    let products: Vec<_> = cases.iter().filter(|case| case["op"] == "gp").collect();
    assert_eq!(products.len(), 17);
    for case in products {
        let signature = &data["algebras"][case["algebra"].as_str().unwrap()];
        let count = |key: &str| signature[key].as_u64().unwrap() as usize;
        let algebra = Algebra::new(count("p"), count("q"), count("r")).unwrap();
        let dense = |sparse: &Value| {
            let mut x = vec![0; algebra.blades()];
            for (mask, coefficient) in sparse.as_object().unwrap() {
                x[mask.parse::<usize>().unwrap()] = coefficient.as_i64().unwrap();
            }
            x
        };
        let result = product(&algebra, &dense(&case["args"][0]), &dense(&case["args"][1]));
        assert_eq!(result, dense(&case["expected"]), "{}", case["id"]);
    }
}

macro_rules! check_rounding {
    ($float:ty) => {
        let digits = <$float>::MANTISSA_DIGITS;
        let unit = (2.0 as $float).powi(-(digits as i32));
        let mut random = Random(2);
        let mut rounded = false;
        for (algebra, metric) in (0..20).flat_map(|_| supported()) {
            let blades = algebra.blades() as i128;
            let [x, y] = [(); 2].map(|_| random.multivector(&algebra, digits));
            let float = |x: &[i64]| x.iter().map(|&c| c as $float * unit).collect::<Vec<_>>();
            let result = product(&algebra, &float(&x), &float(&y));
            let exact = exact_product(&metric, &wide(&x), &wide(&y));
            for (k, (&got, want)) in result.iter().zip(exact).enumerate() {
                let error = ((got / unit / unit) as i128 - want).abs();
                let size: i128 = (0..x.len())
                    .filter(|a| sort_axes(&metric, *a, a ^ k).1 != 0)
                    .map(|a| (i128::from(x[a]) * i128::from(y[a ^ k])).abs())
                    .sum();
                let within = error * ((1 << digits) - blades) <= blades * size;
                assert!(within, "{metric:?} {k}");
                rounded |= error != 0;
            }
        }
        assert!(rounded);
    };
}

#[test]
fn floating_point_stays_within_the_error_bound() {
    check_rounding!(f32);
    check_rounding!(f64);
}

#[test]
fn terms_follow_the_left_mask_and_skip_shared_null_axes() {
    let plane = Algebra::new(2, 0, 0).unwrap();
    let large = 2f64.powi(54);
    let x = [large, -large, 1.0, 0.0];
    assert_eq!(product(&plane, &x, &[1.0, 0.0, 1.0, 1.0])[2], 1.0);

    let null = Algebra::new(0, 0, 1).unwrap();
    let x = [1.0, f64::INFINITY];
    assert_eq!(product(&null, &x, &x), x);
}

#[test]
fn bad_input_is_an_error() {
    assert_eq!(Algebra::new(6, 0, 0), Err(Error::TooManyAxes));
    assert_eq!(Algebra::new(usize::MAX, 1, 0), Err(Error::TooManyAxes));
    assert_eq!(Algebra::new(1, 0, 2), Err(Error::UnsupportedSignature));
    let algebra = Algebra::new(3, 0, 0).unwrap();
    assert_eq!(algebra.blade_product(8, 0), Err(Error::MaskOutOfRange));
    assert_eq!(algebra.blade_product(0, 8), Err(Error::MaskOutOfRange));
    for (x, y, out) in [(7, 8, 8), (8, 9, 8), (8, 8, 7)] {
        let result = algebra.geometric(&vec![0; x], &vec![0; y], &mut vec![0; out]);
        assert_eq!(result, Err(Error::WrongLength));
    }
}
