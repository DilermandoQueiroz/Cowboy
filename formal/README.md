# Formal proofs

Lean 4 proofs about Cowboy's geometric product. Using, building or changing the library does not need
anything in this folder.

## What is proved

For every number of axes, every commutative ring and every diagonal metric, null axes included, in exact arithmetic:

| Statement | Theorem |
|---|---|
| The scalar blade is an identity on both sides | `bladeProduct_zero_left`, `bladeProduct_zero_right` |
| A generator squares to its metric entry | `bladeProduct_gen_self` |
| Distinct generators anticommute | `bladeProduct_gen_anticomm` |
| The product of scaled blades is associative | `scaledMul_assoc` |
| Dense multivectors form an associative algebra with identity | `Multivector.mul_assoc`, `one_mul`, `mul_one`, and the `Algebra` instance |
| The dense product of two basis blades is their blade product | `Multivector.blade_mul_blade` |
| Dense multivectors are isomorphic to Mathlib's `CliffordAlgebra` of the form `∑ i, g i * v i ^ 2` | `cliffordEquiv`, `cliffordEquiv_ι` |
| The isomorphism sends the ordered product of a mask's generators to its basis blade | `cliffordEquiv_cliffordBlade` |
| Those products multiply in `CliffordAlgebra` as the blade product says | `cliffordBlade_mul` |

Axis `i` is bit `i` of a mask, and a mask stands for the product of its generators in increasing axis order.
`g i` is the metric entry of axis `i`.

### Reversion, grade involution and norm

The grade `k` of a mask is its number of set bits. On grade `k`, `reverse` has the sign `(-1)^(k(k-1)/2)` and `involute`
has the sign `(-1)^k`. `normSquared x` is the coefficient of `reverse x * x` at mask 0. These results are about the
formulas, not about code that computes them.

| Statement | Theorem |
|---|---|
| The reverse of a product is the product of the reverses in the opposite order | `Multivector.reverse_mul` |
| The grade involution of a product is the product of the grade involutions | `Multivector.involute_mul` |
| `cliffordEquiv` carries Mathlib's `reverse` and `involute` to these two | `cliffordEquiv_reverse`, `cliffordEquiv_involute` |
| `normSquared x` is the sum over masks `a` of `m(a) x[a]^2`, with `m(a)` the product of the metric entries of `a` | `Multivector.normSquared_eq` |

### Grades and the products defined by mask tests

`gradePart k x` keeps the coefficients of `x` on masks of grade `k`. The four products keep the terms of `x * y` whose
masks `a` and `b` pass a test. Each equals its definition by grades, for whole multivectors: take the part of grade `r`
of `x` and of grade `s` of `y`, keep one grade of their product, and add over all `r` and `s`. These results are about
the formulas, not about code that computes them.

| Product | Mask test | Grade kept | Theorems, in the namespace `Multivector` |
|---|---|---|---|
| `outer` | `a & b = 0` | `r + s` | `outer_gradePart`, `outer_eq_sum` |
| `leftContraction` | `a & b = a` | `s - r`, and zero when `r > s` | `leftContraction_gradePart`, `leftContraction_eq_sum` |
| `rightContraction` | `a & b = b` | `r - s`, and zero when `s > r` | `rightContraction_gradePart`, `rightContraction_eq_sum` |
| `scalarProduct` | `a = b` | 0 | `scalarProduct_eq` |

### Complements and the regressive product

`pseudoscalar` is the blade `I` of all the axes. `rightComplement` and `leftComplement` send a blade to the blade of the
remaining axes with a sign, and use no metric. `regressive x y` is the left complement of the outer product of the right
complements of `x` and `y`. These results are about the formulas, not about code that computes them.

| Statement, in the namespace `Multivector` | Theorem |
|---|---|
| For a basis blade `a`, the outer product of `a` and its right complement is `I` | `blade_outer_rightComplement` |
| For a basis blade `a`, the outer product of its left complement and `a` is `I` | `leftComplement_outer_blade` |
| Each complement undoes the other | `leftComplement_rightComplement`, `rightComplement_leftComplement` |
| On grade `k` they differ by the sign `(-1)^(k(n-k))` | `rightComplement_gradePart` |
| `I` is an identity of the regressive product on both sides | `pseudoscalar_regressive`, `regressive_pseudoscalar` |
| The outer and regressive products are associative | `outer_assoc`, `regressive_assoc` |

### Inverse through the reverse

Over any field, and for any diagonal metric. `inverseViaReverse x` is `reverse x / s`, with `s` the coefficient of
`x * reverse x` at mask 0. The condition is that `x * reverse x` is the scalar `s` and `s` is not zero. These results are
about the formula in exact arithmetic, with no tolerance, and not about code that computes it.

| Statement, in the namespace `Multivector` | Theorem |
|---|---|
| Under the condition, `inverseViaReverse x` is an inverse of `x` on both sides | `mul_inverseViaReverse`, `inverseViaReverse_mul` |
| An inverse on one side is an inverse on the other side | `mul_eq_one_symm` |
| When `x * reverse x` is zero, `x` has no inverse on either side | `no_inverse_of_mul_reverse_eq_zero` |

### Gradients

If a loss has gradient `w` at `x * y`, then its gradient in `x` is `gradLeft y w` and its gradient in `y` is `gradRight x w`:

```text
gradLeft(y, w)[a]  = sum over b of coeff(a,b) y[b] w[a XOR b]
gradRight(x, w)[b] = sum over a of coeff(a,b) x[a] w[a XOR b]
```

`coeff(a,b)` is the coefficient of the blade product: the sign times the metric factor.

| Statement, in the namespace `Multivector` | Theorem |
|---|---|
| The two formulas are the gradients of the product, over the real numbers | `hasCoeffGradientAt_mul_left`, `hasCoeffGradientAt_mul_right` |
| The gradients of `gradLeft` and `gradRight` are again one of the three operations | `hasCoeffGradientAt_gradLeft_left` and the three like it |
| Over any commutative ring, each formula is the only one with its adjoint identity | `eq_gradLeft_iff`, `eq_gradRight_iff` |
| The short form `w * reverse(y)` fails for every metric with an axis whose square is not 1 | `gradLeft_ne_short_form` |
| The short form equals `gradLeft y w` for all `y` and `w` exactly when every axis squares to 1 | `gradLeft_eq_mul_reverse_iff` |

`gradLeft_ne_short_form` takes `y` and `w` equal to one generator, which is its own reverse.

## What is proved through translation

`blade_sign` in [blade_sign.rs](../crates/cowboy-core/src/blade_sign.rs) ends, does not panic, and returns the coefficient
`coeff` of the blade product. The theorem is `blade_sign_spec`.

- It holds for any metric of at most 32 axes with entries -1, 0 or 1, and for any two `u32` masks. Mask bits at or above the
  number of axes are ignored: the result is the coefficient of the masks without them.
- It is about [CowboyCore.lean](CowboyRust/CowboyCore.lean), which [Charon](https://github.com/AeneasVerif/charon) and
  [Aeneas](https://github.com/AeneasVerif/aeneas) generate from the Rust source. So it also relies on both tools, on Aeneas's
  Lean model of Rust integers and slices, and on the Rust compiler.

## What is not covered

- Polarity, and the inverse of a multivector for which `x * reverse x` is not a scalar.
- The rest of the Rust core: `Algebra::new`, `Algebra::blade_product` and the loop of the dense product. They are tested.
- The Python package, GPU kernels, the backward of any of them, and floating point.

## Check the proofs

Needs [elan](https://github.com/leanprover/elan), git and about 6 GB of disk.

```bash
cd formal
lake exe cache get Cowboy.lean CowboyRust.lean Audit.lean
lake build --wfail
```

The first `lake` command downloads prebuilt Mathlib files. Without it, Mathlib compiles from source, which takes hours.
`LEAN_NUM_THREADS=2` limits the memory used. To change versions, set `MATHLIB_NO_CACHE_ON_UPDATE=1` before `lake update`, or it
downloads all of Mathlib.

## Update the translation

CI fails when `blade_sign.rs` no longer gives the committed translation. Moving its lines is enough, because the translation
records line numbers. To update it, install Charon, Aeneas and the Rust nightly they use with the commands of the
`translation` job in [proofs.yml](../.github/workflows/proofs.yml), put the two programs on `PATH`, and run
`formal/check-translation.sh --update`, which does not need Lean. Then check the proofs, because the theorem may no longer
hold. Do not edit `CowboyCore.lean` by hand.

## Rules

- No `sorry`, no added axioms, no `native_decide`.
- [Audit.lean](Audit.lean) restates each main theorem and the definitions it depends on, and fails the build if a listed
  theorem uses an axiom beyond Lean's standard three. It covers only what it lists, so add every new main theorem there.
- A change to `Audit.lean` changes what Cowboy claims, so a person reviews it.
