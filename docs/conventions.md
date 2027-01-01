# Mathematical conventions of Cowboy

Status: accepted, 2027-01-01.

This document can be read on its own. It fixes what every Cowboy operation will mean, so that the Rust
core, the Python API, GPU kernels and Lean proofs all speak about the same functions. So far the
[Rust core](../crates/cowboy-core/) has sections 1 to 7. Its
[Python package](../python/cowboy/) and the [Lean proofs](../formal/README.md) cover only the geometric
product.

## Context

Libraries for geometric algebra agree on the geometric product and disagree on almost everything
named around it. A wrong sign does not crash; a network trains on it. Cowboy therefore has to state its
conventions before writing code. We read and ran [kingdon](https://github.com/tBuLi/kingdon) 3.3.1 and
[clifford](https://github.com/pygae/clifford) 1.5.1, and read
[GATr](https://github.com/Qualcomm-AI-research/geometric-algebra-transformer) at commit `f8ed601`,
including its stored product tables.

## Decision

### 1. Algebra and axis order

An algebra is an ordered list of axis squares `g[0..n)`, each +1, -1 or 0. The axes are orthogonal.
`Cl(p,q,r)` lists the **r null axes first**, then p positive, then q negative.

| Algebra | Squares | Labels |
|---|---|---|
| Cl(3,0) | +1 +1 +1 | e1 e2 e3 |
| Cl(3,0,1), PGA | 0 +1 +1 +1 | e0 e1 e2 e3 |
| Cl(4,1) | +1 +1 +1 +1 -1 | e1 e2 e3 e4 e5 |

Labels start at 0 when r = 1 and at 1 when r = 0. Algebras with r > 1 are outside the first version.

### 2. Blades

A basis blade is a mask: bit i set means axis i is a factor. The blade is the product of its axes in
**ascending bit order**. In Cl(3,0), e12 is 3 and e13 is 5; e31 is not a basis blade, it is -e13. The
grade is the number of set bits. `I` is the mask `2^n - 1`.

Masks must be **below 2^n**. A higher bit names an axis the algebra does not have, and nothing in this
document defines a result for it.

### 3. Geometric product

For basis blades a and b:

```text
a b = c(a, b) * blade(a XOR b)

c(a, b) = s(a, b) * m(a & b)
s(a, b) = (-1) ^ #{ (i, j) : i in a, j in b, i > j }
m(u)    = product of g[i] for i in u,  m(0) = 1
```

Here c is the full coefficient, s is only the sign and m is only the metric factor. The product of
multivectors is the bilinear extension. A shared null axis makes the term zero.

Associativity has a short proof. Write `s(a,b) = (-1)^e(a,b)`. Modulo 2, e is bilinear under XOR, so
both bracketings of `a b d` have exponent `e(a,b) + e(a,d) + e(b,d)`. Both metric factors reduce to
`m(axes present in at least two of a, b, d)`.

### 4. Products derived from it

With a of grade r and b of grade s, keep only the part of `a b` of the stated grade. On basis blades
each rule is a mask test, and the coefficient is `c(a, b)` from section 3.

| Operation | Grade kept | Mask test | Metric needed |
|---|---|---|---|
| `outer`, a ^ b | r + s | `a & b == 0` | no |
| `left_contraction`, a ⌋ b | s - r | `a & b == a` | yes |
| `right_contraction`, a ⌊ b | r - s | `a & b == b` | yes |
| `scalar_product`, <a b>_0 | 0 | `a == b` | yes |
| `norm_squared`, <~x x>_0 | 0 | sum over blades a of `m(a) * x_a^2` | yes |

The scalar product applies no reversion. `norm_squared` may be negative, and may be zero for a non-zero
multivector.

`grade` keeps the part of one multivector of the stated grade. It is zero for a grade above n.

### 5. Involutions

| Operation | Sign on grade k | k = 0, 1, 2, 3, 4, 5 |
|---|---|---|
| `reverse`, ~a | (-1)^(k(k-1)/2) | + + - - + + |
| `involute` | (-1)^k | + - + - + - |
| `conjugate` | (-1)^(k(k+1)/2) | + - - + + - |

### 6. Duality

Three separate operations, and **no operation called `dual`** in the core.

| Operation | Definition on a basis blade | Exists for |
|---|---|---|
| `right_complement`, J | `a ^ J(a) = I` | every metric |
| `left_complement`, J' | `J'(a) ^ a = I` | every metric |
| `polarity` | `a I^-1` | r = 0 only, otherwise an error |

Both complements are extended linearly and use no metric. Each undoes the other, and they differ by
`(-1)^(k(n-k))`, so they are equal for odd n.

The regressive product is `a v b = J'( J(a) ^ J(b) )`. `I` is its identity. In PGA, where points are
trivectors, it joins points into lines and planes.

### 7. Inverses

`inverse_via_reverse(x) = ~x / s` when `x ~x` is the non-zero scalar s. The result is a two-sided inverse.
Otherwise the operation is an error, never a number:

| Error | Condition | What it says about x |
|---|---|---|
| `ReverseProductNotScalar` | `x ~x` has a non-scalar part | Nothing: 2 + e1 fails here and has the inverse (2 - e1)/3 |
| `ReverseProductZero` | `x ~x = 0` | x has no inverse: it is zero, or a zero divisor such as e0 |

In floating point, rounding can leave small non-scalar coefficients in `x ~x`, so the caller passes a
tolerance t. There is no default. Write p for `x ~x` and s for its scalar part. Then p counts as a scalar
when `|p_k| <= t |s|` for every non-scalar blade k. With t > 0 the result may be only an approximate inverse,
or x may have no inverse: in Cl(1,0), 1 - e1 with t = 1 gives (1 - e1)/2, and 1 - e1 is a zero divisor.

- `ReverseProductNotScalar` is also the error when p has an infinite or NaN coefficient, and when t is
  negative or NaN.
- `ReverseProductZero` can be wrong about x when p is zero only through underflow or rounding. In `f64`,
  1e-200 has an inverse, but its square underflows to zero.
- When s loses its digits to underflow or to cancellation, neither the test nor the result is reliable, even
  with t = 0. Scaling x helps only with underflow.
- The result itself can overflow: when s is small, a coefficient of `~x / s` can be infinite, without an error.

**Success does not show that x is a versor.** In Cl(3,0), x = 1 + e123 has `x ~x = 2`, and (1 - e123)/2 is its
inverse, but x mixes even and odd grades, so it is not a product of vectors. This is why neither the
function nor its errors mention versors.

A general inverse is a different operation with its own conditions. kingdon 3.3.1 returns an empty
multivector for the inverse of e0, without an error.

### 8. Rotations

The transformation is `R x ~R` with `R ~R = 1`. The rotor for angle t in the unit 2-blade B, with
`B^2 = -1`, is `cos(t/2) - sin(t/2) B`. With B = e12 it turns e1 towards e2.

In PGA, vectors are planes: `a x + b y + c z + d = 0` is written `a e1 + b e2 + c e3 + d e0`. So the plane
x = 0 is e1, and the plane x = d is `e1 - d e0`. With this convention the same rotor sign gives the
translation `R = 1 - (d/2) e01`, and `R e1 ~R = e1 - d e0`: it moves the plane x = 0 to x = d.

### 9. Dense order

Coefficient i of a dense multivector belongs to the blade with mask i. For Cl(3,0):
`1, e1, e2, e12, e3, e13, e23, e123`. Other orders are explicit conversions, never a silent setting.

## Where others differ

| Topic | kingdon | clifford | GATr | Cowboy 2021 | Cowboy |
|---|---|---|---|---|---|
| PGA null axis | first, e0 | first | first, e0 | last, undeclared | first, e0 |
| Null axes when r = 2 | last | first | not supported | last | not in the first version |
| Blade order shown or stored | by grade, then name | by grade, then name | by grade, then name | by mask | by mask |
| Symbol `\|` or `inner` | grade \|r-s\|, scalars included | grade \|r-s\|, zero for scalars | <~a b>_0, a number | none | no such name |
| `dual` in Cl(3,0) | `a I^-1` | `a I^-1` | not supported | `a I^-1`, wrong size of I | no such name |
| `dual` in PGA | right complement | right complement | right complement | wrong | no such name |
| Join | J'(J(a) ^ J(b)) | J'(J(a) ^ J(b)) | J(J(a) ^ J(b)), times a reference factor | same as J' form, n = 3 only | J'(J(a) ^ J(b)) |
| Rotor sign | not checked | not checked | not checked | + sin(t/2) B | - sin(t/2) B |

Three of these change signs in practice:

- **`dual` changes meaning with the metric.** In Cl(3,0) the right complement of e1 is +e23, but
  `dual()` in both libraries gives -e23. The two agree on grades 2 and 3 and are opposite on grades 0 and 1.
  Code written for Cl(3,0) and moved to PGA changes sign silently.
- **GATr's join** applies the same dual twice instead of undoing it. Its result is opposite to the
  regressive product when the output has grade 1 or 3: 40 of 256 basis pairs. GATr multiplies it by a
  reference component, so its networks are consistent, but the numbers cannot be compared directly.
- **`2 | e1`** is 2 e1 in kingdon and 0 in clifford.

GATr's product tables equal section 3 with the null axis first, on all 256 pairs, after reordering.

## Why these choices

- **Null axis first.** All three libraries do it for Cl(3,0,1). With it last, a blade such as e01 would
  be stored as e10 = -e01, and every comparison would need sign corrections. The cost is that embedding
  Cl(3,0) in PGA shifts masks by one bit; no sign changes, because the order of the axes is preserved.
- **Index equals mask.** It needs no lookup table, so there is none to get wrong in Rust, on a GPU or in
  Lean. Grade order makes each grade a contiguous slice, which neural layers may prefer. That is a
  question for a benchmark, and the order can change at the tensor level without changing this document.
- **Left contraction and not "inner".** It follows one rule for all grades, scalars included, and
  projection is `(v ⌋ B) B^-1` without special cases.
- **Complements instead of Hodge or polarity for the join.** They exist when `I` has no inverse.
- **No `dual`, no `inner`.** A user who types them should get an error that lists the exact names.

## Consequences

- To exchange data with grade-ordered libraries, entry i of their array is the blade with mask:
  Cl(3,0) `0 1 2 4 3 5 6 7`; Cl(3,0,1) `0 1 2 4 8 3 5 9 6 10 12 7 11 13 14 15`. No signs change for the
  three libraries when the axes are in the order above.
- What other libraries write as `x.inner(y)` is `x.left_contraction(y)` or `x.scalar_product(y)` here,
  depending on what was meant.
- The rotor sign of the [2021 version](../legacy/NOTES.md) changes. Its masks, signs and contractions do not.

## Evidence

These checks ran on 2027-01-01, on a CPU, with scripts that are not in this repository.

- A literal implementation of sections 3 to 7 was compared with an explicit matrix model. Products and
  involutions are equal on every basis blade and pair in Cl(3,0), Cl(3,0,1) and Cl(4,1), and
  associativity holds on every triple.
- kingdon and clifford equal the same matrix model. clifford has no right contraction to compare.
- The matrix model multiplies complex matrices and uses no masks. clifford computes signs with the same
  algorithm as section 3, so it is weaker evidence for the sign.
- Of 87 regression cases, 54 were derived by hand. All sources agree on all of them, after the
  comparison exposed one sign mistake in a hand derivation, now corrected.

## Formal proof

Only the geometric product, section 3, has proofs in Lean. They are in [formal/](../formal/README.md) and
hold in exact arithmetic, for any number of axes and any squares. The main statements are:

1. The product of two basis blades is associative, including null axes:
   `c(a, b) * c(a XOR b, d) = c(b, d) * c(a, b XOR d)`.
2. Dense multivectors with this product form an associative algebra with identity.
3. The mask product is the Clifford product of Mathlib for the diagonal form g.

One statement is proved through translation, so it also relies on the tools that translate Rust to Lean and
on the Rust compiler:

- The function `blade_sign` of the Rust core returns the coefficient `c(a, b)` defined in Lean, for at most
  32 axes with squares -1, 0 or 1.

These have no proof in this repository yet. In this order, for masks below 2^n and axes in any order:

4. `~(a b) = ~b ~a`, and `norm_squared` equals its sum `m(a) * x_a^2`, which depends on the sign of
   reversion.
5. The four mask tests of section 4 equal their grade definitions.
6. `J'(J(a)) = a`, `I v a = a` and `a v I = a`.
7. `inverse_via_reverse` is a two-sided inverse under its condition.

The gradients of the geometric product are proved too, in exact arithmetic and for any diagonal metric. If
a loss L has gradient w at `x y`, its gradients in x and y are:

```text
dL/dx[a] = sum over b of c(a, b) * y[b] * w[a XOR b]
dL/dy[b] = sum over a of c(a, b) * x[a] * w[a XOR b]
```
