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

The last one takes `y` equal to one generator, and relies on a vector being its own reverse. Lean does not define the reverse yet.

## What is not covered

- Reversion, grades, and the outer, inner and regressive products.
- Any code that runs: Rust, Python, GPU kernels, the backward of any of them, and floating point.

## Check the proofs

Needs [elan](https://github.com/leanprover/elan), git and about 6 GB of disk.

```bash
cd formal
lake exe cache get Cowboy.lean Audit.lean
lake build --wfail
```

The first `lake` command downloads prebuilt Mathlib files. Without it, Mathlib compiles from source, which takes hours.
`LEAN_NUM_THREADS=2` limits the memory used. To change versions, set `MATHLIB_NO_CACHE_ON_UPDATE=1` before `lake update`, or it
downloads all of Mathlib.

## Rules

- No `sorry`, no added axioms, no `native_decide`.
- [Audit.lean](Audit.lean) restates each main theorem and the definitions it depends on, and fails the build if a listed
  theorem uses an axiom beyond Lean's standard three. It covers only what it lists, so add every new main theorem there.
- A change to `Audit.lean` changes what Cowboy claims, so a person reviews it.
