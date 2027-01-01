use cowboy_core::{Algebra, MAX_AXES, Scalar};
use serde_json::Value;

pub fn supported() -> impl Iterator<Item = (Algebra, Vec<i8>)> {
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

pub fn axes(mask: usize) -> Vec<usize> {
    (0..MAX_AXES).filter(|i| mask >> i & 1 == 1).collect()
}

pub fn sort_axes(metric: &[i8], a: usize, b: usize) -> (usize, i8) {
    sort(metric, [axes(a), axes(b)].concat())
}

/// Sorts a product of axes by swapping neighbours and cancelling pairs.
pub fn sort(metric: &[i8], mut word: Vec<usize>) -> (usize, i8) {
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

pub fn blade(algebra: &Algebra, mask: usize) -> Vec<i64> {
    let mut x = vec![i64::ZERO; algebra.blades()];
    x[mask] = i64::ONE;
    x
}

pub struct Case<S> {
    pub id: String,
    pub algebra: Algebra,
    pub args: Vec<Vec<S>>,
    pub expected: Result<Vec<S>, String>,
}

pub fn regression_cases<S: Scalar>(op: &str, parse: fn(&Value) -> Option<S>) -> Vec<Case<S>> {
    let text = include_str!("../../../../tests/data/regression-cases.json");
    let data: Value = serde_json::from_str(text).unwrap();
    let cases = data["cases"].as_array().unwrap().iter();
    let read = |case: &Value| {
        let signature = &data["algebras"][case["algebra"].as_str().unwrap()];
        let count = |key: &str| signature[key].as_u64().unwrap() as usize;
        let algebra = Algebra::new(count("p"), count("q"), count("r")).unwrap();
        let dense = |sparse: &Value| {
            let mut x = vec![S::ZERO; algebra.blades()];
            for (mask, coefficient) in sparse.as_object().unwrap() {
                x[mask.parse::<usize>().unwrap()] = parse(coefficient).unwrap();
            }
            x
        };
        Case {
            id: case["id"].to_string(),
            args: case["args"].as_array().unwrap().iter().map(dense).collect(),
            expected: match case["expected"]["error"].as_str() {
                Some(error) => Err(error.to_string()),
                None => Ok(dense(&case["expected"])),
            },
            algebra,
        }
    };
    cases.filter(|case| case["op"] == op).map(read).collect()
}
