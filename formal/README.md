# Formal proofs

Lean 4 proofs about the product that Cowboy computes. Using, building or changing the library does not need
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

Axis `i` is bit `i` of a mask, and a mask stands for the product of its generators in increasing axis order.

## What is not covered

- The link to Mathlib's `CliffordAlgebra`.
- Reversion, grades, and the outer, inner and regressive products.
- Gradients.
- Any code that runs: Rust, Python, GPU kernels and floating point.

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
