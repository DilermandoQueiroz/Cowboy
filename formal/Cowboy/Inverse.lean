module

public import Cowboy.Reversion
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Inverse through the reverse

Over a field, when `x * reverse x` is a non-zero scalar `s`, the multivector `reverse x / s` is an
inverse of `x` on both sides. A right inverse is enough, because the algebra has finite dimension.
-/

@[expose] public section

namespace Cowboy

namespace Multivector

variable {n : ℕ} {K : Type*} [Field K] {g : Fin n → K}

/-- `reverse x / s`, with `s` the coefficient of `x * reverse x` at the scalar blade. -/
def inverseViaReverse (x : Multivector g) : Multivector g := ((x * reverse x) 0)⁻¹ • reverse x

instance : Module.Finite K (Multivector g) := inferInstanceAs (Module.Finite K (BitVec n → K))

/-- In finite dimension a right inverse is also a left inverse. -/
theorem mul_eq_one_symm {x y : Multivector g} (h : x * y = 1) : y * x = 1 := by
  have hs : Function.Surjective (LinearMap.mulLeft K x) := fun z =>
    ⟨y * z, by rw [LinearMap.mulLeft_apply, ← _root_.mul_assoc, h, _root_.one_mul]⟩
  refine LinearMap.injective_iff_surjective.mpr hs ?_
  simp only [LinearMap.mulLeft_apply]
  rw [← _root_.mul_assoc, h, _root_.one_mul, _root_.mul_one]

theorem mul_inverseViaReverse {x : Multivector g} {s : K} (hs : s ≠ 0)
    (h : x * reverse x = s • 1) : x * inverseViaReverse x = 1 := by
  have h0 : (x * reverse x) 0 = s := by rw [h]; simp [one_def, blade_apply]
  rw [inverseViaReverse, mul_smul_comm, h0, h, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem inverseViaReverse_mul {x : Multivector g} {s : K} (hs : s ≠ 0)
    (h : x * reverse x = s • 1) : inverseViaReverse x * x = 1 :=
  mul_eq_one_symm (mul_inverseViaReverse hs h)

/-- When `x * reverse x` is zero, `x` has no inverse on either side. -/
theorem no_inverse_of_mul_reverse_eq_zero {x : Multivector g} (h : x * reverse x = 0)
    (y : Multivector g) : x * y ≠ 1 ∧ y * x ≠ 1 := by
  have key : y * x ≠ 1 := fun hy => by
    have hr : reverse x = 0 := by
      rw [← _root_.one_mul (reverse x), ← hy, _root_.mul_assoc, h, mul_zero]
    have hx : x = 0 := ext fun m => by
      have hm := congrArg (fun z : Multivector g => z m) hr
      simpa [reverse_apply] using hm
    have h1 := congrArg (fun z : Multivector g => z 0) hy
    simp [hx, one_def, blade_apply] at h1
  exact ⟨fun hy => key (mul_eq_one_symm hy), key⟩

end Multivector

end Cowboy
