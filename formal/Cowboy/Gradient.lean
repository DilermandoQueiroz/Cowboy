module

public import Cowboy.Multivector
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gradient of the geometric product

If a loss has coefficient gradient `w` at `x * y`, its gradient in `x` is `gradLeft y w` and its
gradient in `y` is `gradRight x w`. The adjoint identities behind this hold over any commutative
ring. The link to derivatives is stated over the real numbers with Mathlib's `HasGradientAt`.

The short form `w * reverse y` is a different function as soon as some axis does not square to 1.
-/

@[expose] public section

namespace Cowboy

open Finset

namespace Multivector

variable {n : ℕ} {R : Type*} [CommRing R] {g : Fin n → R}

attribute [-simp] BitVec.getLsbD_eq_getElem

/-- Sum of the products of matching coefficients. It does not use the metric. -/
def pair (u v : Multivector g) : R := ∑ m, u m * v m

/-- The trilinear form behind the product and its two gradients. -/
def trilinear (x y w : Multivector g) : R :=
  ∑ a, ∑ b, coeff g a b * x a * y b * w (a ^^^ b)

/-- Gradient of `x * y` in `x`, for the incoming gradient `w`. -/
def gradLeft (y w : Multivector g) : Multivector g :=
  fun a => ∑ b, coeff g a b * y b * w (a ^^^ b)

/-- Gradient of `x * y` in `y`, for the incoming gradient `w`. -/
def gradRight (x w : Multivector g) : Multivector g :=
  fun b => ∑ a, coeff g a b * x a * w (a ^^^ b)

theorem pair_comm (u v : Multivector g) : pair u v = pair v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem pair_blade (u : Multivector g) (a : BitVec n) : pair u (blade g a) = u a := by
  rw [pair, sum_eq_single a] <;> simp +contextual [blade_apply]

theorem pair_add_right (u v z : Multivector g) : pair u (v + z) = pair u v + pair u z := by
  simp [pair, mul_add, sum_add_distrib]

theorem pair_smul_right (r : R) (u v : Multivector g) : pair u (r • v) = r * pair u v := by
  simp only [pair, smul_apply, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- A multivector is determined by its pairings. -/
theorem ext_pair {u v : Multivector g} (h : ∀ z, pair u z = pair v z) : u = v :=
  ext fun m => by simpa using h (blade g m)

/-! ## The three operations share one trilinear form -/

theorem pair_mul (x y w : Multivector g) : pair w (x * y) = trilinear x y w := by
  simp only [pair, trilinear, mul_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (xorEquiv a)]
  refine sum_congr rfl fun b _ => ?_
  simp only [xorEquiv, Equiv.coe_fn_mk, xor_cancel]
  ring

theorem pair_gradLeft (x y w : Multivector g) : pair x (gradLeft y w) = trilinear x y w := by
  simp only [pair, trilinear, gradLeft, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem pair_gradRight (x y w : Multivector g) : pair y (gradRight x w) = trilinear x y w := by
  simp only [pair, trilinear, gradRight, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-! ## Adjoint identities

Each operation is linear in each argument, and its adjoint is one of the other two. -/

theorem pair_mul_left (w h y : Multivector g) : pair w (h * y) = pair h (gradLeft y w) := by
  rw [pair_mul, pair_gradLeft]

theorem pair_mul_right (w x h : Multivector g) : pair w (x * h) = pair h (gradRight x w) := by
  rw [pair_mul, pair_gradRight]

theorem pair_gradLeft_left (u h w : Multivector g) :
    pair u (gradLeft h w) = pair h (gradRight u w) := by
  rw [pair_gradLeft, pair_gradRight]

theorem pair_gradLeft_right (u y h : Multivector g) :
    pair u (gradLeft y h) = pair h (u * y) := by
  rw [pair_gradLeft, pair_mul]

theorem pair_gradRight_left (u h w : Multivector g) :
    pair u (gradRight h w) = pair h (gradLeft u w) := by
  rw [pair_gradRight, pair_gradLeft]

theorem pair_gradRight_right (u x h : Multivector g) :
    pair u (gradRight x h) = pair h (x * u) := by
  rw [pair_gradRight, pair_mul]

/-- `gradLeft y w` is the only multivector with its adjoint identity. -/
theorem eq_gradLeft_iff (y w z : Multivector g) :
    z = gradLeft y w ↔ ∀ h, pair w (h * y) = pair h z := by
  refine ⟨fun e h => e ▸ pair_mul_left w h y, fun e => ext_pair fun h => ?_⟩
  rw [pair_comm, ← e, pair_mul_left, pair_comm]

/-- `gradRight x w` is the only multivector with its adjoint identity. -/
theorem eq_gradRight_iff (x w z : Multivector g) :
    z = gradRight x w ↔ ∀ h, pair w (x * h) = pair h z := by
  refine ⟨fun e h => e ▸ pair_mul_right w x h, fun e => ext_pair fun h => ?_⟩
  rw [pair_comm, ← e, pair_mul_right, pair_comm]

/-! ## The short form `w * reverse y`

Take `y = w` equal to one generator. A single vector is its own reverse, so the short form is
`w * y`. Its scalar coefficient is the square of the generator, and the true one is 1. -/

theorem gradLeft_gen_gen (g : Fin n → R) (i : Fin n) :
    gradLeft (blade g (gen i)) (blade g (gen i)) 0 = 1 := by
  rw [gradLeft, sum_eq_single (gen i)]
  · simp [blade_apply]
  · intro b _ hb; simp [blade_apply, hb]
  · simp

theorem gen_mul_gen (g : Fin n → R) (i : Fin n) :
    (blade g (gen i) * blade g (gen i)) 0 = g i := by
  have h : coeff g (gen i) (gen i) = g i := congrArg Prod.snd (bladeProduct_gen_self g i)
  simp [blade_mul_blade, blade_apply, h]

/-- The short form fails for every metric with an axis that does not square to 1. -/
theorem gradLeft_ne_short_form (g : Fin n → R) {i : Fin n} (hi : g i ≠ 1) :
    gradLeft (blade g (gen i)) (blade g (gen i)) ≠ blade g (gen i) * blade g (gen i) := by
  intro h
  have h0 := congrArg (fun z : Multivector g => z 0) h
  simp only [gradLeft_gen_gen, gen_mul_gen] at h0
  exact hi h0.symm

/-! ## Derivatives over the real numbers -/

section Real

variable {g : Fin n → ℝ}

/-- `L` is differentiable at `x`, and `w` is its gradient with respect to the coefficients of `x`:
Mathlib's gradient in the Euclidean space of coefficients. -/
def HasCoeffGradientAt (L : Multivector g → ℝ) (w x : Multivector g) : Prop :=
  HasGradientAt (fun u : EuclideanSpace ℝ (BitVec n) => L (WithLp.ofLp u))
    (WithLp.toLp 2 w) (WithLp.toLp 2 x)

theorem inner_toLp (u v : Multivector g) :
    inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (BitVec n)) (WithLp.toLp 2 v) = pair u v := by
  rw [PiLp.inner_apply, pair]
  exact sum_congr rfl fun m _ => mul_comm _ _

/-- Chain rule for a map with an adjoint for `pair`. Such a map is linear. -/
theorem HasCoeffGradientAt.comp_adjoint {L : Multivector g → ℝ}
    {F G : Multivector g → Multivector g} {w x : Multivector g} (hL : HasCoeffGradientAt L w (F x))
    (adj : ∀ u h, pair u (F h) = pair h (G u)) :
    HasCoeffGradientAt (fun z => L (F z)) (G w) x := by
  have hadd : ∀ u v, F (u + v) = F u + F v := fun u v => ext_pair fun z => by
    rw [pair_comm _ z, pair_comm _ z, pair_add_right, adj, adj, adj, pair_comm (u + v),
      pair_add_right, pair_comm u, pair_comm v]
  have hsmul : ∀ (r : ℝ) u, F (r • u) = r • F u := fun r u => ext_pair fun z => by
    rw [pair_comm _ z, pair_comm _ z, pair_smul_right, adj, adj, pair_comm (r • u),
      pair_smul_right, pair_comm u]
  let A : EuclideanSpace ℝ (BitVec n) →ₗ[ℝ] EuclideanSpace ℝ (BitVec n) :=
    { toFun := fun u => WithLp.toLp 2 (F (WithLp.ofLp u))
      map_add' := fun u v => congrArg (WithLp.toLp 2) (hadd (WithLp.ofLp u) (WithLp.ofLp v))
      map_smul' := fun r u => congrArg (WithLp.toLp 2) (hsmul r (WithLp.ofLp u)) }
  let p : EuclideanSpace ℝ (BitVec n) := WithLp.toLp 2 x
  have hA : HasFDerivAt (fun u => A u) (LinearMap.toContinuousLinearMap A) p :=
    (LinearMap.toContinuousLinearMap A).hasFDerivAt
  have hL' : HasFDerivAt (fun u : EuclideanSpace ℝ (BitVec n) => L (WithLp.ofLp u))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (BitVec n)) (WithLp.toLp 2 w)) (A p) :=
    hasGradientAt_iff_hasFDerivAt.mp hL
  refine hasGradientAt_iff_hasFDerivAt.mpr ((hL'.comp p hA).congr_fderiv ?_)
  refine ContinuousLinearMap.ext fun h => ?_
  exact (inner_toLp w (F (WithLp.ofLp h))).trans <| (adj w (WithLp.ofLp h)).trans <|
    (pair_comm _ _).trans (inner_toLp (G w) (WithLp.ofLp h)).symm

/-- The entries of a coefficient gradient are the partial derivatives. -/
theorem HasCoeffGradientAt.hasDerivAt {L : Multivector g → ℝ} {w x : Multivector g}
    (hL : HasCoeffGradientAt L w x) (m : BitVec n) :
    HasDerivAt (fun t : ℝ => L (x + t • blade g m)) (w m) 0 := by
  have h := (hasGradientAt_iff_hasFDerivAt.mp hL).hasLineDerivAt (WithLp.toLp 2 (blade g m))
  have hv : inner ℝ (WithLp.toLp 2 w : EuclideanSpace ℝ (BitVec n)) (WithLp.toLp 2 (blade g m)) =
      w m := by
    rw [inner_toLp, pair_blade]
  rw [← hv]
  exact h

variable {L : Multivector g → ℝ} {x y w u : Multivector g}

theorem hasCoeffGradientAt_mul_left (hL : HasCoeffGradientAt L w (x * y)) :
    HasCoeffGradientAt (fun z => L (z * y)) (gradLeft y w) x :=
  hL.comp_adjoint (F := (· * y)) (G := gradLeft y) fun u h => pair_mul_left u h y

theorem hasCoeffGradientAt_mul_right (hL : HasCoeffGradientAt L w (x * y)) :
    HasCoeffGradientAt (fun z => L (x * z)) (gradRight x w) y :=
  hL.comp_adjoint (F := (x * ·)) (G := gradRight x) fun u h => pair_mul_right u x h

theorem hasCoeffGradientAt_gradLeft_left (hL : HasCoeffGradientAt L u (gradLeft y w)) :
    HasCoeffGradientAt (fun z => L (gradLeft z w)) (gradRight u w) y :=
  hL.comp_adjoint (F := (gradLeft · w)) (G := (gradRight · w)) fun u h => pair_gradLeft_left u h w

theorem hasCoeffGradientAt_gradLeft_right (hL : HasCoeffGradientAt L u (gradLeft y w)) :
    HasCoeffGradientAt (fun z => L (gradLeft y z)) (u * y) w :=
  hL.comp_adjoint (F := gradLeft y) (G := (· * y)) fun u h => pair_gradLeft_right u y h

theorem hasCoeffGradientAt_gradRight_left (hL : HasCoeffGradientAt L u (gradRight x w)) :
    HasCoeffGradientAt (fun z => L (gradRight z w)) (gradLeft u w) x :=
  hL.comp_adjoint (F := (gradRight · w)) (G := (gradLeft · w)) fun u h => pair_gradRight_left u h w

theorem hasCoeffGradientAt_gradRight_right (hL : HasCoeffGradientAt L u (gradRight x w)) :
    HasCoeffGradientAt (fun z => L (gradRight x z)) (x * u) w :=
  hL.comp_adjoint (F := gradRight x) (G := (x * ·)) fun u h => pair_gradRight_right u x h

end Real

end Multivector

end Cowboy
