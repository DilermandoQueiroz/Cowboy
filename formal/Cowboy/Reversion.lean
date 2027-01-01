module

public import Cowboy.Clifford
public import Cowboy.Gradient

/-!
# Reversion, grade involution and norm

The reverse of a blade of grade `k` is the blade times `(-1) ^ (k * (k - 1) / 2)`, and its grade
involution is the blade times `(-1) ^ k`. Both are extended linearly, and both agree with Mathlib's.
-/

@[expose] public section

namespace Cowboy

open Finset

variable {n : ℕ} {R : Type*} [CommRing R]

attribute [-simp] BitVec.getLsbD_eq_getElem

/-- The grade of a mask: the number of its set bits. -/
def grade (a : BitVec n) : ℕ := ∑ i : Fin n, if a.getLsbD i then 1 else 0

@[simp] theorem grade_zero : grade 0#n = 0 := by simp [grade]

@[simp] theorem grade_gen (i : Fin n) : grade (gen i) = 1 := by simp [grade]

/-- Reversing a blade swaps every pair of its generators once. -/
theorem swaps_self (a : BitVec n) : swaps a a = grade a * (grade a - 1) / 2 := by
  have h : swaps a a + swaps a a + grade a = grade a * grade a := by
    have hd : grade a = ∑ i : Fin n, ∑ j : Fin n, if i = j ∧ a.getLsbD i then 1 else 0 :=
      sum_congr rfl fun i _ => by simp [ite_and]
    have hs : swaps a a =
        ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ a.getLsbD i ∧ a.getLsbD j then 1 else 0 := by
      rw [swaps, sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [and_comm]
    nth_rw 1 [hs]
    nth_rw 1 [hd]
    rw [swaps, grade, sum_mul_sum]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · cases a.getLsbD i <;> cases a.getLsbD j <;> simp [h, h.ne, h.not_gt]
    · subst h; cases a.getLsbD i <;> simp
    · cases a.getLsbD i <;> cases a.getLsbD j <;> simp [h, h.ne', h.not_gt]
  rw [Nat.mul_sub_one]
  omega

theorem neg_one_pow_grade_xor (a b : BitVec n) :
    ((-1) ^ grade (a ^^^ b) : R) = (-1) ^ grade a * (-1) ^ grade b := by
  simp only [grade, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb]

theorem neg_one_pow_mul_self (k : ℕ) : ((-1) ^ k * (-1) ^ k : R) = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Exchanging two blades changes the coefficient by the signs of the three reverses. -/
theorem coeff_swap (g : Fin n → R) (a b : BitVec n) :
    (-1) ^ swaps (a ^^^ b) (a ^^^ b) * coeff g a b =
      (-1) ^ swaps a a * (-1) ^ swaps b b * coeff g b a := by
  simp only [coeff, sign_xor_left, sign_xor_right, BitVec.and_comm b a]
  linear_combination ((-1) ^ swaps a a * (-1) ^ swaps b b * (-1) ^ swaps b a *
    metricFactor g (a &&& b) : R) * neg_one_pow_mul_self (R := R) (swaps a b)

namespace Multivector

variable {g : Fin n → R}

/-- The reverse: the sign `(-1) ^ (k * (k - 1) / 2)` on grade `k`. -/
def reverse (x : Multivector g) : Multivector g :=
  fun a => (-1) ^ (grade a * (grade a - 1) / 2) * x a

/-- The grade involution: the sign `(-1) ^ k` on grade `k`. -/
def involute (x : Multivector g) : Multivector g := fun a => (-1) ^ grade a * x a

/-- The coefficient of `reverse x * x` at the scalar blade. -/
def normSquared (x : Multivector g) : R := (reverse x * x) 0

theorem reverse_apply (x : Multivector g) (a : BitVec n) :
    reverse x a = (-1) ^ swaps a a * x a := by rw [swaps_self]; rfl

theorem involute_apply (x : Multivector g) (a : BitVec n) :
    involute x a = (-1) ^ grade a * x a := rfl

theorem reverse_add (x y : Multivector g) : reverse (x + y) = reverse x + reverse y :=
  ext fun _ => mul_add _ _ _

theorem involute_add (x y : Multivector g) : involute (x + y) = involute x + involute y :=
  ext fun _ => mul_add _ _ _

theorem reverse_smul_blade (r : R) (a : BitVec n) :
    reverse (r • blade g a) = ((-1) ^ (grade a * (grade a - 1) / 2) * r) • blade g a := by
  ext m
  by_cases h : m = a <;> simp [reverse, blade_apply, h]

theorem involute_smul_blade (r : R) (a : BitVec n) :
    involute (r • blade g a) = ((-1) ^ grade a * r) • blade g a := by
  ext m
  by_cases h : m = a <;> simp [involute, blade_apply, h]

theorem reverse_mul (x y : Multivector g) : reverse (x * y) = reverse y * reverse x := by
  ext m
  rw [reverse_apply, mul_apply, mul_apply, mul_sum, ← Equiv.sum_comp (xorEquiv m)]
  refine sum_congr rfl fun b _ => ?_
  have h1 : m ^^^ b ^^^ m = b := by rw [BitVec.xor_comm, xor_cancel]
  have h2 : b ^^^ m = m ^^^ b := BitVec.xor_comm _ _
  have h := coeff_swap g (m ^^^ b) b
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h
  simp only [xorEquiv, Equiv.coe_fn_mk, h1, h2, reverse_apply]
  linear_combination (x (m ^^^ b) * y b) * h

theorem involute_mul (x y : Multivector g) : involute (x * y) = involute x * involute y := by
  ext m
  rw [involute_apply, mul_apply, mul_apply, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := neg_one_pow_grade_xor (R := R) a (a ^^^ m)
  rw [xor_cancel] at h
  simp only [involute_apply, h]
  ring

/-- `normSquared` is a sum of squares weighted by the metric. -/
theorem normSquared_eq (x : Multivector g) :
    normSquared x = ∑ a, metricFactor g a * x a ^ 2 := by
  rw [normSquared, mul_apply]
  refine sum_congr rfl fun a _ => ?_
  have h0 : a ^^^ 0 = a := BitVec.xor_zero
  rw [h0, reverse_apply, coeff, BitVec.and_self]
  linear_combination (metricFactor g a * x a ^ 2) * neg_one_pow_mul_self (R := R) (swaps a a)

/-- The short form of the left gradient is right exactly when every axis squares to 1. -/
theorem gradLeft_eq_mul_reverse_iff (g : Fin n → R) :
    (∀ y w : Multivector g, gradLeft y w = w * reverse y) ↔ ∀ i, g i = 1 := by
  refine ⟨fun h i => by_contra fun hi => gradLeft_ne_short_form g hi ?_, fun hg y w => ?_⟩
  · have hr := reverse_smul_blade (g := g) 1 (gen i)
    simp only [grade_gen, one_smul, tsub_self, mul_zero, Nat.zero_div, pow_zero, mul_one] at hr
    rw [h, hr]
  · have hm (u : BitVec n) : metricFactor g u = 1 := by simp [metricFactor, hg]
    ext a
    rw [gradLeft, mul_apply]
    refine Eq.trans (sum_congr rfl fun b _ => ?_) (Equiv.sum_comp (xorEquiv a) _)
    have h1 : a ^^^ b ^^^ a = b := by rw [BitVec.xor_comm, xor_cancel]
    simp only [xorEquiv, Equiv.coe_fn_mk, h1, reverse_apply, coeff, hm, sign_xor_left]
    linear_combination (-(-1) ^ swaps a b * y b * w (a ^^^ b)) *
      neg_one_pow_mul_self (R := R) (swaps b b)

end Multivector

open Multivector

/-- The reverse is Mathlib's. -/
theorem cliffordEquiv_reverse (g : Fin n → R) (u : CliffordAlgebra (diagForm g)) :
    cliffordEquiv g (CliffordAlgebra.reverse u) = reverse (cliffordEquiv g u) := by
  induction u using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
      one_def, show (0 : BitVec n) = 0#n from rfl, reverse_smul_blade]
    simp
  | ι v =>
    rw [CliffordAlgebra.reverse_ι, cliffordEquiv_ι]
    ext m
    simp only [vec_apply, reverse, Multivector.sum_apply, Multivector.smul_apply, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : m = gen i <;> simp [blade_apply, h]
  | mul u v hu hv => rw [CliffordAlgebra.reverse.map_mul, map_mul, hu, hv, map_mul, reverse_mul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, reverse_add]

/-- The grade involution is Mathlib's. -/
theorem cliffordEquiv_involute (g : Fin n → R) (u : CliffordAlgebra (diagForm g)) :
    cliffordEquiv g (CliffordAlgebra.involute u) = involute (cliffordEquiv g u) := by
  induction u using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
      one_def, show (0 : BitVec n) = 0#n from rfl, involute_smul_blade]
    simp
  | ι v =>
    rw [CliffordAlgebra.involute_ι, map_neg, cliffordEquiv_ι, ← neg_one_smul R]
    ext m
    simp only [vec_apply, involute, Multivector.sum_apply, Multivector.smul_apply, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : m = gen i <;> simp [blade_apply, h]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv, map_mul, involute_mul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, involute_add]

end Cowboy
