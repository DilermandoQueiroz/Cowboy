# Formal proofs

Lean 4 proofs about Cowboy's geometric product and the Rust function that computes its signs. Using, building or changing
the library does not need anything in this folder.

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

## What is proved through translation

`blade_sign` in [blade_sign.rs](../crates/cowboy-core/src/blade_sign.rs) ends, does not panic, and returns the coefficient
`coeff` of the blade product. The theorem is `blade_sign_spec`.

- It holds for any metric of at most 32 axes with entries -1, 0 or 1, and for any two `u32` masks. Mask bits at or above the
  number of axes are ignored: the result is the coefficient of the masks without them.
- It is about [CowboyCore.lean](CowboyRust/CowboyCore.lean), which [Charon](https://github.com/AeneasVerif/charon) and
  [Aeneas](https://github.com/AeneasVerif/aeneas) generate from the Rust source. So it also relies on both tools, on Aeneas's
  Lean model of Rust integers and slices, and on the Rust compiler.

## What is not covered

- Reversion, grades, and the outer, inner and regressive products.
- Gradients.
- The rest of the Rust core: `Algebra::new`, `Algebra::blade_product` and the loop of the dense product. They are tested.
- Python, GPU kernels and floating point.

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
